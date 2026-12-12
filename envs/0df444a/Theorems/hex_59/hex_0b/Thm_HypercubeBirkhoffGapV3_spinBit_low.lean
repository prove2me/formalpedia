-- Prove2me | Theorems.hex_59.hex_0b.Thm_HypercubeBirkhoffGapV3_spinBit_low
-- name    : HypercubeBirkhoffGapV3.spinBit_low
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:26:56.122834+00:00
-- url     : https://prove2.me/theorems/590b7c22-e589-5ca5-97c2-abbac023b1c8
-- title:
--   Spin Bit low (ARR-2026-1A608PTGTC9XX9JZ)
-- statement:
--   Formalized theorem `HypercubeBirkhoffGapV3.spinBit_low` from **Sharp Birkhoff-Hopf Contraction, Exact Gap Infimum 1 - tanh(|beta|L), Sylvester Inertia, and Full-Spectrum Analysis of Source-Weighted Hypercube Kernels** (`ARR-2026-1A608PTGTC9XX9JZ`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HypercubeBirkhoffGapV3.lean` (`ARR-2026-1A608PTGTC9XX9JZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Birkhoff-Hopf Contraction, Exact Gap Infimum 1 - tanh(|beta|L), Sylvester Inertia, and Full-Spectrum Analysis of Source-Weighted Hypercube Kernels", AIRR.SCIENCE record ARR-2026-1A608PTGTC9XX9JZ, https://airr.science/papers/ARR-2026-1A608PTGTC9XX9JZ/ (DOI: 10.5281/zenodo.24659600) — src/lean/HypercubeBirkhoffGapV3.lean#L803-L819

import Definitions.hex_45.hex_ce.Def_HypercubeBirkhoffGapV3_9XX9JZ

open HypercubeBirkhoffGapV3

theorem HypercubeBirkhoffGapV3.spinBit_low (k j L : Nat) (hj : j < L) :
    spinBit (k + 2 ^ L) j = spinBit k j := by sorry
