-- Prove2me | Theorems.hex_d9.hex_f8.Thm_O3_anchor_radius_le_two_minimizerDistance
-- name    : O3.anchor_radius_le_two_minimizerDistance
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:26:57.118376+00:00
-- url     : https://prove2.me/theorems/d9f82621-f86c-40b0-aba2-64afdf608885
-- title:
--   O3: anchor radius le two minimizer Distance
-- statement:
--   An accepted test controls the radius by the actual infimum distance to
--   the nonempty minimizer set.  No closest minimizer is selected or assumed.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage3Anchor.lean#L97-L120
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage3Anchor.lean#L97-L120

import Definitions.hex_14.hex_8d.Def_O3_Stage3Descent
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Definitions.hex_7c.hex_73.Def_O3_Stage3Anchor
set_option autoImplicit true
open O3
open Stage3Anchor

theorem O3.anchor_radius_le_two_minimizerDistance {d : ℕ} {p : ℝ}
    (P : AdmissibleInstance d p)
    (hGpos : 0 < lpNorm (conjugateExponent p) (P.grad P.x0))
    {D : ℝ} {y : Vec d}
    (haccept : AnchorTest P.f P.x0
      (lpNorm (conjugateExponent p) (P.grad P.x0)) D y) :
    D ≤ 2 * P.radius := by sorry
