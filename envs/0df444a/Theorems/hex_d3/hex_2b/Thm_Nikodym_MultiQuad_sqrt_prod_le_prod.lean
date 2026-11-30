-- Prove2me | Theorems.hex_d3.hex_2b.Thm_Nikodym_MultiQuad_sqrt_prod_le_prod
-- name    : Nikodym.MultiQuad.sqrt_prod_le_prod
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:11:07.123749+00:00
-- url     : https://prove2.me/theorems/d32bf0a5-ea6f-5f4e-8c1e-7597243a72ef
-- title:
--   Multi Quad: sqrt prod le prod
-- statement:
--   Blueprint K03: `√r_T ≤ r_T ≤ ∏ j, r j`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Basis.lean#L186-L197
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Basis.lean#L186-L197

import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
import Definitions.hex_8a.hex_fd.Def_Nikodym_MultiQuadratic_Kummer
import Definitions.hex_5b.hex_19.Def_Nikodym_MultiQuadratic_Basis
set_option autoImplicit true
open Finset
open scoped symmDiff
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ} {r : Fin m → ℕ}

theorem Nikodym.MultiQuad.sqrt_prod_le_prod (hr1 : ∀ j, 1 < r j) (T : Finset (Fin m)) :
    Real.sqrt (∏ j ∈ T, (r j : ℝ)) ≤ ∏ j, (r j : ℝ) := by sorry
