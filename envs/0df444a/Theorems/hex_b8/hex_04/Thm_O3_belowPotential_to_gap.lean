-- Prove2me | Theorems.hex_b8.hex_04.Thm_O3_belowPotential_to_gap
-- name    : O3.belowPotential_to_gap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:51:19.563315+00:00
-- url     : https://prove2.me/theorems/b8048646-7fcd-4805-8464-402be98f1d1e
-- title:
--   O3: below Potential to gap
-- statement:
--   Pure final division step from the potential invariant and evaluation at
--   the regularized minimizer.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage4AlgebraRadius.lean#L203-L222
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage4AlgebraRadius.lean#L203-L222

import Definitions.hex_06.hex_23.Def_O3_BelowTwo
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_1d.hex_1f.Def_O3_Stage4AlgebraRadius
set_option autoImplicit true
open O3

theorem O3.belowPotential_to_gap {A sigma D phiXa phiXlambda psiStar h : ℝ}
    (hA : 0 < A) (hsigma : 0 < sigma)
    (hinvariant : A * phiXa ≤ psiStar)
    (hevaluation : psiStar ≤ h + A * phiXlambda)
    (hh : h ≤ D ^ 2 / (2 * sigma)) :
    phiXa - phiXlambda ≤ D ^ 2 / (2 * sigma * A) := by sorry
