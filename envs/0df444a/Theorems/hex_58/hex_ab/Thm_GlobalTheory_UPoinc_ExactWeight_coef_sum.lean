-- Prove2me | Theorems.hex_58.hex_ab.Thm_GlobalTheory_UPoinc_ExactWeight_coef_sum
-- name    : GlobalTheory.UPoinc.ExactWeight.coef_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T10:30:35.574894+00:00
-- url     : https://prove2.me/theorems/58abce78-5cf1-520d-a64b-c5787c648901
-- title:
--   Exact Weight: coef sum
-- statement:
--   The Exact Weight construction uses the coef sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightPartAttainsBoundUniqueShortestVector.lean#L24-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightPartAttainsBoundUniqueShortestVector.lean#L24-L34

import Mathlib
import Definitions.hex_14.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGenLab
import Definitions.hex_ec.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_WeightSpaceValuesIntegralTorsionBoundShortestVec
import Definitions.hex_07.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormThetaConstantLePrimitiveGeneratorScale
import Definitions.hex_67.hex_62.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SectionValueAtTorsionPointEqSumTerms
import Definitions.hex_f2.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValueAtFormalTorsion
import Definitions.hex_52.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaConstantValuationsUnitsEveryCoset
import Definitions.hex_54.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UTorsClosed
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_4a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightPartAttainsBoundUniqueShortestVector
import Theorems.hex_04.hex_0a.Thm_GlobalTheory_TermSize_coef_sum
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.UPoinc.USum GlobalTheory.UT
noncomputable section
open GlobalTheory GlobalTheory.UPoinc GlobalTheory.UPoinc.ExactWeight
open GlobalTheory.ZH.WeightBound GlobalTheory.ZH.GlobalGen GlobalTheory.TorusExt
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F] {k : ℕ}
  {g : GtPtF D F} {w : GlobalTheory.UT.Frm D F k g.b}

theorem GlobalTheory.UPoinc.ExactWeight.coef_sum (hw : w.IsGen) {J : Type} [Fintype J] (b : J → F) (Ψ : J → Fam D F k) (χ : D.X) :
    coef (∑ j, b j • Ψ j) g w χ = ∑ j, b j * coef (Ψ j) g w χ := by sorry
