# A gap between EPPA and Aut-coherent EPPA numbers of graphs

**Author:** Linh V. H. Le · [1-Page Proof Overview (PDF)](proof-overview.pdf) · [Full Note (PDF)](NOTE.pdf) ([`NOTE.tex`](NOTE.tex))

We prove that for the 10-vertex blow-up $G = C_5[\overline{K}_2]$, the smallest EPPA-witness has $100$ vertices—uniquely the Higman–Sims graph—whereas no $100$-vertex graph is an $\mathrm{Aut}$-coherent EPPA-witness, giving $\mathrm{eppa}(G) = 100 < \mathrm{autCeppa}(G)$. This gives a positive answer to Question 4.20 (and hence Question 4.18) of Bradley-Williams, Cameron, Hubička, and Konečný, *EPPA numbers of graphs*, *J. Combin. Theory Ser. B* 170 (2025), 203–224 (`arXiv:2311.07995`).

## Verification

All 158 finite group-theoretic certificates (C0–C6) are recomputed from scratch with zero caching using SageMath and GAP 4 (`primgrp`, `transgrp`, `SmallGrp`, `AtlasRep`):

```bash
python3 verify_alt.py
```

By default `verify_alt.py` looks for `sage` on `PATH` (or set `SAGE_PYTHON=/path/to/sage-python`). It runs in roughly 30–45 seconds across 6 worker processes and exits `0` if and only if every certificate passes.

## Contact & License

Contact: `vhlinhle@gmail.com` · Licensed under [Apache-2.0](LICENSE).
