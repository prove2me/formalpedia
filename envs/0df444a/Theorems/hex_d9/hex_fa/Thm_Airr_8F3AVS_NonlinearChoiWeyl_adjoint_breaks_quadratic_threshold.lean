-- Prove2me | Theorems.hex_d9.hex_fa.Thm_Airr_8F3AVS_NonlinearChoiWeyl_adjoint_breaks_quadratic_threshold
-- name    : Airr_8F3AVS.NonlinearChoiWeyl.adjoint_breaks_quadratic_threshold
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:31:52.648346+00:00
-- url     : https://prove2.me/theorems/d9faf83f-741e-53c3-b39a-d523f80a74be
-- title:
--   Adjoint breaks quadratic threshold: Theorem 3.2 breaks the quadratic threshold `2n` for every `n >= 3`:
-- statement:
--   Theorem 3.2 breaks the quadratic threshold `2n` for every `n >= 3`:
--       `K_NL(n, 1, n) >= n^2 > 2n`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_8F3AVS.NonlinearChoiWeyl.adjoint_breaks_quadratic_threshold` from `src/lean/NonlinearChoiWeyl.lean` (`ARR-2026-5B0SSE6BHG8F3AVS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Nonlinear Choi-Jamiolkowski Duality, Projective Unitary d-Designs, and Exponential Growth of the k-Positivity Threshold", AIRR.SCIENCE record ARR-2026-5B0SSE6BHG8F3AVS, https://airr.science/papers/ARR-2026-5B0SSE6BHG8F3AVS/ — src/lean/NonlinearChoiWeyl.lean#L227-L231

import Definitions.hex_59.hex_51.Def_NonlinearChoiWeyl_8F3AVS

open Airr_8F3AVS.NonlinearChoiWeyl Airr_8F3AVS.NonlinearChoiWeyl.GInt Airr_8F3AVS.NonlinearChoiWeyl.Q4 Airr_8F3AVS.NonlinearChoiWeyl.ZPhi Airr_8F3AVS.NonlinearChoiWeyl.EInt Airr_8F3AVS NonlinearChoiWeyl GInt ZPhi EInt

theorem Airr_8F3AVS.NonlinearChoiWeyl.adjoint_breaks_quadratic_threshold (n : Nat) (hn : n ≥ 3) : n * n > 2 * n := by sorry
