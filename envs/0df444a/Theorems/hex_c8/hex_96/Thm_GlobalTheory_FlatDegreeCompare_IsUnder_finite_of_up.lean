-- Prove2me | Theorems.hex_c8.hex_96.Thm_GlobalTheory_FlatDegreeCompare_IsUnder_finite_of_up
-- name    : GlobalTheory.FlatDegreeCompare.IsUnder.finite_of_up
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:55:00.058709+00:00
-- url     : https://prove2.me/theorems/c8967f01-bccc-5a5f-8e41-6981251ca0b1
-- title:
--   Is Under: finite of up
-- statement:
--   The Is Under construction uses the finite of up property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatDegreeStatementOfDegreeTheorem.lean#L173-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatDegreeStatementOfDegreeTheorem.lean#L173-L177

import Mathlib
import Definitions.hex_67.hex_b6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EigenvectorLieDegree
import Definitions.hex_49.hex_37.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_AdelicDegreeTameRamification
import Definitions.hex_51.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VecMulMapEqZero
import Definitions.hex_8a.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmFieldAbelianTameIff
import Definitions.hex_b4.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuadraticSubfieldRootDiscriminant
import Definitions.hex_19.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_NormalFormsEqOfKeyDataIsoComplex
import Definitions.hex_10.hex_10.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsRigTransport
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_42.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PushInvertibleIffOfIsReduced
import Definitions.hex_f5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsModuliSchemePolarizedAbelianLevel
import Definitions.hex_96.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCRing
import Definitions.hex_c7.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FieldSizeMonotone
import Definitions.hex_46.hex_14.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLevelGoodAtAllPrimesAndIdx
import Definitions.hex_0d.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LevelOfSplitAndLevelCoeffExist
import Definitions.hex_f5.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelExistsAfterBaseChange
import Definitions.hex_f6.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodReductionModelEverywhereStatement
import Definitions.hex_b1.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsQProjOverOfIsIso
import Definitions.hex_9e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RamificationWeightedLogNormSumStatement
import Definitions.hex_84.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbeddingSumDegreeFormulaStatement
import Definitions.hex_62.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealCountUnderExtensionStatement
import Definitions.hex_6f.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenbasisBaseChangeStatement
import Definitions.hex_c4.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenbasisSignatureExistsStatement
import Definitions.hex_ac.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanNormSquareExists
import Definitions.hex_b2.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanNormSquareBaseChangeStatement
import Definitions.hex_55.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonarchimedeanNormBaseChangeStatement
import Definitions.hex_db.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatDegreeStatementOfDegreeTheorem
import Theorems.hex_19.hex_2e.Thm_GlobalTheory_Ex_OneGen_ThG_up
import Theorems.hex_1a.hex_16.Thm_GlobalTheory_TateIsoFieldExt_up
import Theorems.hex_db.hex_37.Thm_GlobalTheory_ZH_WeightBound_support

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.CM Matrix
open GlobalTheory GlobalTheory.FlatDegreeCompare
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {k k' : Type} [Field k] [NumberField k] [Field k'] [NumberField k'] {i : k →+* k'}
variable {π : HeightOneSpectrum (𝓞 k') → HeightOneSpectrum (𝓞 k)} {ε : HeightOneSpectrum (𝓞 k') → ℕ}

theorem GlobalTheory.FlatDegreeCompare.IsUnder.finite_of_up (h : IsUnder i π ε) {r : HeightOneSpectrum (𝓞 k) → ℝ}
    (hr : (Function.support (up π ε r)).Finite) : (Function.support r).Finite := by sorry
