-- Prove2me | Theorems.hex_74.hex_29.Thm_GroundTheory_Global_map_genEval_map
-- name    : GroundTheory.Global.map_genEval_map
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:42:24.754366+00:00
-- url     : https://prove2.me/theorems/74296cdf-dbfa-5600-9553-37d4724680b6
-- title:
--   Global: map gen Eval map
-- statement:
--   The Global construction uses the map gen Eval map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/RespectsAddUniversal.lean#L167-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/RespectsAddUniversal.lean#L167-L171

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

theorem GroundTheory.Global.map_genEval_map {L M : Type*} [Field L] [Algebra F L] [Field M] [Algebra F M]
    [DecidableEq L] [DecidableEq M] (τ : L →ₐ[F] M) {P : (E.baseChange L).toAffine.Point}
    (hP : IsGenPt E P) (hP' : IsGenPt E (Point.map τ P)) :
    Point.map (genEval E (Point.map τ P) hP') Q = Point.map τ (Point.map (genEval E P hP) Q) := by sorry
