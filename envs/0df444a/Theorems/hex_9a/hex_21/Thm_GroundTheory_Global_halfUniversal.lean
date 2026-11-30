-- Prove2me | Theorems.hex_9a.hex_21.Thm_GroundTheory_Global_halfUniversal
-- name    : GroundTheory.Global.halfUniversal
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:43:06.336018+00:00
-- url     : https://prove2.me/theorems/9a21597a-7097-5b58-8eeb-d6abbe6cdf0e
-- title:
--   Global: half Universal
-- statement:
--   The Global construction uses the half Universal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/RespectsAddUniversal.lean#L173-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/RespectsAddUniversal.lean#L173-L212

import Mathlib
import Definitions.hex_bd.hex_98.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogeny
import Definitions.hex_2f.hex_b6.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_ReductionTorsion
import Definitions.hex_d2.hex_9d.Def_GroundTheory_GlobalFields_ComplexMultiplication_RespectsAddUniversal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
noncomputable section
open Polynomial WeierstrassCurve WeierstrassCurve.Affine GroundTheory.Arith.Abelian IntermediateField
universe u
variable {F : Type u} [Field F]
variable (E : WeierstrassCurve F) [E.IsElliptic]
variable {E} {E' : WeierstrassCurve F} [E'.IsElliptic]
  (Q : (E'.baseChange E.toAffine.FunctionField).toAffine.Point)

theorem GroundTheory.Global.halfUniversal (hQ : UnivAdd Q) {L M : Type*} [Field L] [Algebra F L] [Field M]
    [Algebra F M] [Algebra L M] [IsScalarTower F L M] [DecidableEq L] [DecidableEq M]
    (A : (E.baseChange L).toAffine.Point) (hA : IsGenPt E A) (B : (E.baseChange M).toAffine.Point)
    (hB : TransOver E L B) :
    Point.map (genEval E _ (hB.add_left A).isGenPt) Q =
      Point.map (genEval E _ (isGenPt_map E (IsScalarTower.toAlgHom F L M) hA)) Q +
        Point.map (genEval E B hB.isGenPt) Q := by sorry
