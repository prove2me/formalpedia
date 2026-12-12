-- Prove2me | Theorems.hex_a3.hex_3d.Thm_HypercubeBirkhoffGapV3_sumFin_add
-- name    : HypercubeBirkhoffGapV3.sumFin_add
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:25:55.17547+00:00
-- url     : https://prove2.me/theorems/a33d4dfa-82c5-514c-9d4a-896baffd6890
-- title:
--   Sum Fin add (ARR-2026-1A608PTGTC9XX9JZ)
-- statement:
--   Formalized theorem `HypercubeBirkhoffGapV3.sumFin_add` from **Sharp Birkhoff-Hopf Contraction, Exact Gap Infimum 1 - tanh(|beta|L), Sylvester Inertia, and Full-Spectrum Analysis of Source-Weighted Hypercube Kernels** (`ARR-2026-1A608PTGTC9XX9JZ`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HypercubeBirkhoffGapV3.lean` (`ARR-2026-1A608PTGTC9XX9JZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Birkhoff-Hopf Contraction, Exact Gap Infimum 1 - tanh(|beta|L), Sylvester Inertia, and Full-Spectrum Analysis of Source-Weighted Hypercube Kernels", AIRR.SCIENCE record ARR-2026-1A608PTGTC9XX9JZ, https://airr.science/papers/ARR-2026-1A608PTGTC9XX9JZ/ (DOI: 10.5281/zenodo.24659600) — src/lean/HypercubeBirkhoffGapV3.lean#L44-L48

import Definitions.hex_45.hex_ce.Def_HypercubeBirkhoffGapV3_9XX9JZ

open HypercubeBirkhoffGapV3

theorem HypercubeBirkhoffGapV3.sumFin_add (f g : Nat → Int) (m : Nat) :
    sumFin (fun i => f i + g i) m = sumFin f m + sumFin g m := by sorry
