-- Prove2me | Theorems.hex_50.hex_5c.Thm_Airr_8F3AVS_NonlinearChoiWeyl_a4_proj_2design_exact
-- name    : Airr_8F3AVS.NonlinearChoiWeyl.a4_proj_2design_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:32:52.869129+00:00
-- url     : https://prove2.me/theorems/505cf969-746d-5de9-89f9-c2796be69729
-- title:
--   A4 proj 2design exact: Theorem 2.3 (Explicit Projective Unitary 2-Design in PSU(2)):
-- statement:
--   Theorem 2.3 (Explicit Projective Unitary 2-Design in PSU(2)):
--       The 12-element chiral tetrahedral group `A4` satisfies EXACT Peter-Weyl
--       orthogonality across all 100 matrix-entry pairs of `rho_{(2)} + rho_{(1,1)}`,
--       proving `K_NL(2, m, 2) <= 12` for EVERY output dimension `m >= 1`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_8F3AVS.NonlinearChoiWeyl.a4_proj_2design_exact` from `src/lean/NonlinearChoiWeyl.lean` (`ARR-2026-5B0SSE6BHG8F3AVS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Nonlinear Choi-Jamiolkowski Duality, Projective Unitary d-Designs, and Exponential Growth of the k-Positivity Threshold", AIRR.SCIENCE record ARR-2026-5B0SSE6BHG8F3AVS, https://airr.science/papers/ARR-2026-5B0SSE6BHG8F3AVS/ — src/lean/NonlinearChoiWeyl.lean#L428-L433

import Definitions.hex_59.hex_51.Def_NonlinearChoiWeyl_8F3AVS

open Airr_8F3AVS.NonlinearChoiWeyl Airr_8F3AVS.NonlinearChoiWeyl.GInt Airr_8F3AVS.NonlinearChoiWeyl.Q4 Airr_8F3AVS.NonlinearChoiWeyl.ZPhi Airr_8F3AVS.NonlinearChoiWeyl.EInt Airr_8F3AVS NonlinearChoiWeyl GInt ZPhi EInt

theorem Airr_8F3AVS.NonlinearChoiWeyl.a4_proj_2design_exact :
    checkA4Sym2Sym2 = true ∧ checkA4Sym2Det = true := by sorry
