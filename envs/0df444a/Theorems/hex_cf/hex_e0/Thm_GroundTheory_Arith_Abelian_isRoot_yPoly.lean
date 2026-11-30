-- Prove2me | Theorems.hex_cf.hex_e0.Thm_GroundTheory_Arith_Abelian_isRoot_yPoly
-- name    : GroundTheory.Arith.Abelian.isRoot_yPoly
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T00:40:07.342878+00:00
-- url     : https://prove2.me/theorems/cfe09417-8348-4993-9a37-5da39c47bd76
-- title:
--   Abelian: is Root y Poly
-- statement:
--   The Abelian construction uses the is Root y Poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/IsogenyFrobenius.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/IsogenyFrobenius.lean#L21-L24

import Mathlib
import Definitions.hex_03.hex_3d.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_Isogeny
import Definitions.hex_19.hex_f3.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyFrobenius
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine IntermediateField
variable {F : Type*} [Field F] [DecidableEq F] (E : WeierstrassCurve F)

theorem GroundTheory.Arith.Abelian.isRoot_yPoly {x y : F} (h : E.toAffine.Equation x y) : (yPoly E x).IsRoot y := by sorry
