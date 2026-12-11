-- Prove2me | Theorems.hex_6b.hex_48.Thm_Airr_8F3AVS_NonlinearChoiWeyl_binom_symm
-- name    : Airr_8F3AVS.NonlinearChoiWeyl.binom_symm
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:34:20.207883+00:00
-- url     : https://prove2.me/theorems/6b4838f6-f0f2-5bc6-a575-87827a8aca8a
-- title:
--   Binom symm: Symmetry `binom n k = binom n (n - k)` for `k <= n`
-- statement:
--   Symmetry `binom n k = binom n (n - k)` for `k <= n`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_8F3AVS.NonlinearChoiWeyl.binom_symm` from `src/lean/NonlinearChoiWeyl.lean` (`ARR-2026-5B0SSE6BHG8F3AVS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Nonlinear Choi-Jamiolkowski Duality, Projective Unitary d-Designs, and Exponential Growth of the k-Positivity Threshold", AIRR.SCIENCE record ARR-2026-5B0SSE6BHG8F3AVS, https://airr.science/papers/ARR-2026-5B0SSE6BHG8F3AVS/ — src/lean/NonlinearChoiWeyl.lean#L53-L72

import Definitions.hex_59.hex_51.Def_NonlinearChoiWeyl_8F3AVS

open Airr_8F3AVS.NonlinearChoiWeyl Airr_8F3AVS.NonlinearChoiWeyl.GInt Airr_8F3AVS.NonlinearChoiWeyl.Q4 Airr_8F3AVS.NonlinearChoiWeyl.ZPhi Airr_8F3AVS.NonlinearChoiWeyl.EInt Airr_8F3AVS NonlinearChoiWeyl GInt ZPhi EInt

theorem Airr_8F3AVS.NonlinearChoiWeyl.binom_symm (n k : Nat) (hk : k ≤ n) : binom n k = binom n (n - k) := by sorry
