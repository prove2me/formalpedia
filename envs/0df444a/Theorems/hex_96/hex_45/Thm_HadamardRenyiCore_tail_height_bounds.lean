-- Prove2me | Theorems.hex_96.hex_45.Thm_HadamardRenyiCore_tail_height_bounds
-- name    : HadamardRenyiCore.tail_height_bounds
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T16:33:37.900188+00:00
-- url     : https://prove2.me/theorems/9645a9fb-4980-5549-a383-31abac722880
-- title:
--   Tail height bounds: Theorem 5: Universal tail-height ceilings (cleared denominators by D > 0):
-- statement:
--   Theorem 5: Universal tail-height ceilings (cleared denominators by D > 0):
--       (i) (D - y)(s x + D) >= 0 (gives b_1 <= 1/s), and (ii) D^2 - y^2 >= 0 (gives b_1 <= y/s).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HadamardRenyiCore.tail_height_bounds` from `src/lean/HadamardRenyiCore.lean` (`ARR-2026-0HWK09032Q996SP0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Symmetric Renyi Entropic Uncertainty for Complex Hadamard Matrices: Hermite-l1 Concentration Envelopes, Mobius Symmetrization, and the Anomalous First-Order Pha", AIRR.SCIENCE record ARR-2026-0HWK09032Q996SP0, https://airr.science/papers/ARR-2026-0HWK09032Q996SP0/ (DOI: 10.5281/zenodo.24641754) — src/lean/HadamardRenyiCore.lean#L145-L159

import Definitions.hex_f5.hex_e7.Def_HadamardRenyiCore_996SP0

open HadamardRenyiCore

theorem HadamardRenyiCore.tail_height_bounds (s x y D : Int) (hs : 0 < s) (hx : 0 ≤ x)
    (hy0 : 0 ≤ y) (hyD : y ≤ D) :
    0 ≤ (D - y) * (s * x + D) ∧ 0 ≤ D * D - y * y := by sorry
