-- Prove2me | Theorems.hex_5f.hex_58.Thm_HypercubeBirkhoffGapV3_sumFin_split_pow2
-- name    : HypercubeBirkhoffGapV3.sumFin_split_pow2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:27:19.699498+00:00
-- url     : https://prove2.me/theorems/5f58b848-52fa-5e28-bce5-3727ab3164d2
-- title:
--   Sum Fin split pow2 (ARR-2026-1A608PTGTC9XX9JZ)
-- statement:
--   Formalized theorem `HypercubeBirkhoffGapV3.sumFin_split_pow2` from **Sharp Birkhoff-Hopf Contraction, Exact Gap Infimum 1 - tanh(|beta|L), Sylvester Inertia, and Full-Spectrum Analysis of Source-Weighted Hypercube Kernels** (`ARR-2026-1A608PTGTC9XX9JZ`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HypercubeBirkhoffGapV3.lean` (`ARR-2026-1A608PTGTC9XX9JZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Birkhoff-Hopf Contraction, Exact Gap Infimum 1 - tanh(|beta|L), Sylvester Inertia, and Full-Spectrum Analysis of Source-Weighted Hypercube Kernels", AIRR.SCIENCE record ARR-2026-1A608PTGTC9XX9JZ, https://airr.science/papers/ARR-2026-1A608PTGTC9XX9JZ/ (DOI: 10.5281/zenodo.24659600) — src/lean/HypercubeBirkhoffGapV3.lean#L853-L865

import Definitions.hex_45.hex_ce.Def_HypercubeBirkhoffGapV3_9XX9JZ

open HypercubeBirkhoffGapV3

theorem HypercubeBirkhoffGapV3.sumFin_split_pow2 (f : Nat → Int) (m : Nat) :
    sumFin f (2 * m) = sumFin f m + sumFin (fun k => f (k + m)) m := by sorry
