-- Prove2me | Theorems.hex_b8.hex_c8.Thm_ParityPackingRigidityCore_thm_even_r_packing_plus_19
-- name    : ParityPackingRigidityCore.thm_even_r_packing_plus_19
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T21:27:42.717913+00:00
-- url     : https://prove2.me/theorems/b8c82325-7d06-59e9-970e-e58e1878e912
-- title:
--   Thm even r packing plus 19: Uniform even-r Schönheim packing bound:
-- statement:
--   Uniform even-r Schönheim packing bound:
--   For BOTH r = 0, 2 (mod 6) (excess 0) and r = 4 (mod 6) (excess 1, since 3*P + 1 = r*(r-2)/2),
--   3 * u + alpha <= 3 * P + 1 and 3 * w <= alpha + 55 imply N = u + w <= P + 18,
--   hence R(2K_2; r, 3, 2) <= P(r, 3, 2) + 19.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ParityPackingRigidityCore.thm_even_r_packing_plus_19` from `src/lean/ParityPackingRigidityCore.lean` (`ARR-2026-0AYXQNJZVJ9F19NQ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Parity-Induced Packing Rigidity and Exact Second-Order Separation for Multi-Intersection Set-Coloring Ramsey Numbers R(2K_2; r, t+1, t)", AIRR.SCIENCE record ARR-2026-0AYXQNJZVJ9F19NQ, https://airr.science/papers/ARR-2026-0AYXQNJZVJ9F19NQ/ (DOI: 10.5281/zenodo.24731612) â€” src/lean/ParityPackingRigidityCore.lean#L223-L232

import Definitions.hex_e7.hex_b3.Def_ParityPackingRigidityCore_9F19NQ

open ParityPackingRigidityCore

theorem ParityPackingRigidityCore.thm_even_r_packing_plus_19 (P u w alpha N : Nat)
    (hN : N = u + w)
    (hbudget : 3 * u + alpha ≤ 3 * P + 1)
    (hw : 3 * w ≤ alpha + 55) :
    N ≤ P + 18 := by sorry
