-- Prove2me | Theorems.hex_69.hex_72.Thm_GlobalTheory_FlagTan_isLieImage_lieComb
-- name    : GlobalTheory.FlagTan.isLieImage_lieComb
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:33:47.580081+00:00
-- url     : https://prove2.me/theorems/69724b6a-e0f5-5c7f-ab51-8b0bb7127dd6
-- title:
--   Flag Tan: is Lie Image lie Comb
-- statement:
--   The Flag Tan construction uses the is Lie Image lie Comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLieCombIffIsCombAt.lean#L41-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLieCombIffIsCombAt.lean#L41-L43

import Mathlib
import Definitions.hex_de.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueIsTanFrameOfIsEmpty
import Definitions.hex_0a.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsTangentModuleUniversalGroupStatement
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Definitions.hex_00.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLieCombIffIsCombAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Frames GlobalTheory.AllWt
open scoped Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FlagTan
open DeRham Cris MonObj
variable {R : Type} [CommRing R] {A : Over (Sp R)} [GrpObj A]

theorem GlobalTheory.FlagTan.isLieImage_lieComb {n : ℕ} (cf : Fin n → R) {f : Fin n → HdR A} {v : Fin n → (epsR R ⟶ A)}
    (h : ∀ i, DeRham.IsLieImage (f i) (v i)) : DeRham.IsLieImage (∑ i, cf i • f i) (lieComb cf v) := by sorry
