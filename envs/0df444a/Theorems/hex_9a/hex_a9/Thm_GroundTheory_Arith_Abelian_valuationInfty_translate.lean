-- Prove2me | Theorems.hex_9a.hex_a9.Thm_GroundTheory_Arith_Abelian_valuationInfty_translate
-- name    : GroundTheory.Arith.Abelian.valuationInfty_translate
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:49:58.185929+00:00
-- url     : https://prove2.me/theorems/9aa91e86-3410-5f78-99a0-7bc5685f6179
-- title:
--   Abelian: valuation Infty translate
-- statement:
--   The Abelian construction uses the valuation Infty translate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/DivisorsTranslate.lean#L353-L405
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/DivisorsTranslate.lean#L353-L405

import Mathlib
import Definitions.hex_bb.hex_d1.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsValuation
import Definitions.hex_03.hex_3d.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_Isogeny
import Definitions.hex_38.hex_ef.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsTranslate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing
  IsDedekindDomain WithZero
open scoped nonZeroDivisors
universe u
variable {F : Type u} [Field F] [DecidableEq F] (W : WeierstrassCurve F)
variable [W.IsElliptic]
variable [IsAlgClosed F]
local notation "ι" => algebraMap F (WeierstrassCurve.Affine.FunctionField
  (WeierstrassCurve.toAffine W))

theorem GroundTheory.Arith.Abelian.valuationInfty_translate (R : W.toAffine.Point) (f : W.toAffine.FunctionField) :
    valuationInfty W (translate W R f) = valuationPoint W R f := by sorry
