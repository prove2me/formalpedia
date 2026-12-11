-- Prove2me | Theorems.hex_cd.hex_2b.Thm_Airr_8F3AVS_NonlinearChoiWeyl_adjoint_threshold_strict_mono
-- name    : Airr_8F3AVS.NonlinearChoiWeyl.adjoint_threshold_strict_mono
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:31:38.924915+00:00
-- url     : https://prove2.me/theorems/cd2ba598-65d6-5e34-87ec-5dc84738f845
-- title:
--   Adjoint threshold strict mono: Strict monotonicity of the exact threshold `c_*(n, k) = (n^2 - k)/k`
-- statement:
--   Strict monotonicity of the exact threshold `c_*(n, k) = (n^2 - k)/k`
--       (cleared of denominators: `(n^2 - k1) * k2 > (n^2 - k2) * k1`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_8F3AVS.NonlinearChoiWeyl.adjoint_threshold_strict_mono` from `src/lean/NonlinearChoiWeyl.lean` (`ARR-2026-5B0SSE6BHG8F3AVS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Nonlinear Choi-Jamiolkowski Duality, Projective Unitary d-Designs, and Exponential Growth of the k-Positivity Threshold", AIRR.SCIENCE record ARR-2026-5B0SSE6BHG8F3AVS, https://airr.science/papers/ARR-2026-5B0SSE6BHG8F3AVS/ — src/lean/NonlinearChoiWeyl.lean#L214-L225

import Definitions.hex_59.hex_51.Def_NonlinearChoiWeyl_8F3AVS

open Airr_8F3AVS.NonlinearChoiWeyl Airr_8F3AVS.NonlinearChoiWeyl.GInt Airr_8F3AVS.NonlinearChoiWeyl.Q4 Airr_8F3AVS.NonlinearChoiWeyl.ZPhi Airr_8F3AVS.NonlinearChoiWeyl.EInt Airr_8F3AVS NonlinearChoiWeyl GInt ZPhi EInt

theorem Airr_8F3AVS.NonlinearChoiWeyl.adjoint_threshold_strict_mono (n k1 k2 : Nat)
    (h1 : 1 ≤ k1) (h12 : k1 < k2) (h2 : k2 ≤ n * n) :
    (n * n - k1) * k2 > (n * n - k2) * k1 := by sorry
