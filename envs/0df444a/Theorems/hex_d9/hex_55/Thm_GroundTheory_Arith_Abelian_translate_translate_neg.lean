-- Prove2me | Theorems.hex_d9.hex_55.Thm_GroundTheory_Arith_Abelian_translate_translate_neg
-- name    : GroundTheory.Arith.Abelian.translate_translate_neg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:51:30.301531+00:00
-- url     : https://prove2.me/theorems/d955f1ff-04f4-5428-b939-9a8d0a6d41e6
-- title:
--   Abelian: translate translate neg
-- statement:
--   The Abelian construction uses the translate translate neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/DivisorsTranslate.lean#L158-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/DivisorsTranslate.lean#L158-L160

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

theorem GroundTheory.Arith.Abelian.translate_translate_neg (R : W.toAffine.Point) (f : W.toAffine.FunctionField) :
    translate W R (translate W (-R) f) = f := by sorry
