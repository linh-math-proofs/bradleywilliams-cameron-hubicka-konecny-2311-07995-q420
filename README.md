# A gap between EPPA and Aut-coherent EPPA numbers of graphs

**Author:** Linh V. H. Le (ORCID: [0009-0009-4743-5806](https://orcid.org/0009-0009-4743-5806))  
**Source Problem:** [arXiv:2311.07995](https://arxiv.org/abs/2311.07995)  
**Read:** [Overview](proof-overview.pdf) · [Research Note](NOTE.pdf)

We give a positive answer to Question 4.20 of Bradley-Williams, Cameron, Hubička, and Konečn\'y (*J.\ Combin.\ Theory Ser.\ B* 170 (2025), 203–224): there exists a finite graph $G$ whose smallest $\Aut$-coherent EPPA-witness has strictly more vertices than its smallest EPPA-witness $\eppa(G)$. Specifically, for the $10$-vertex blow-up $G = C_5[\overline{K}_2]$ we prove that $\eppa(G) = 100 < \autCeppa(G)$, with the $100$-vertex Higman–Sims graph as the unique minimal EPPA-witness. Every automorphism of the Higman–Sims graph stabilizing an induced copy of $G$ and swapping every vertex with its twin has order $4$, obstructing any homomorphic extension $\Aut(G) \to \Aut(H)$ on $100$ vertices. As observed by Bradley-Williams et al., this also implies a positive answer to their Question 4.18. The finite group-theoretic classifications in degrees up to $100$ rely on the classification of primitive permutation groups of degree at most $100$ and are accompanied by standalone GAP/SageMath verification scripts.

## Repository layout

| path | what |
|---|---|
| [`proof-overview.pdf`](proof-overview.pdf) | Short standalone Overview of the result, obstruction, and proof mechanism |
| [`NOTE.pdf`](NOTE.pdf) / [`NOTE.tex`](NOTE.tex) | Complete self-contained Research Note (PDF and LaTeX source) |
| [`CITATION.cff`](CITATION.cff), [`LICENSE`](LICENSE) | Citation metadata and Apache-2.0 license |

## Notes

- **AI assistance.** The proof search, computational verification, and exposition were developed with extensive assistance from AI language models. AI systems are not authors; the author takes full responsibility for the released work.

## License

This repository is licensed under the Apache License, Version 2.0 (SPDX: `Apache-2.0`); see [`LICENSE`](LICENSE).

## Citation

Citation metadata is also provided in [`CITATION.cff`](CITATION.cff):

```bibtex
@misc{le_2026_bradleywilliams_cameron_hubicka_konecny_2311_07995_q420,
  author       = {Linh V. H. Le},
  title        = {A gap between EPPA and Aut-coherent EPPA numbers of graphs},
  year         = {2026},
  url          = {https://github.com/linh-math-proofs/bradleywilliams-cameron-hubicka-konecny-2311-07995-q420}
}
```
