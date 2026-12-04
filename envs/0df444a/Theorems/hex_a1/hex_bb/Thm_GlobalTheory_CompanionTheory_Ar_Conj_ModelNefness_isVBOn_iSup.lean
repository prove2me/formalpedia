-- Prove2me | Theorems.hex_a1.hex_bb.Thm_GlobalTheory_CompanionTheory_Ar_Conj_ModelNefness_isVBOn_iSup
-- name    : GlobalTheory.CompanionTheory.Ar.Conj.ModelNefness.isVBOn_iSup
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T06:30:51.20259+00:00
-- url     : https://prove2.me/theorems/a1bbf76d-abe6-58fe-bf19-b7dd625d9587
-- title:
--   Model Nefness: is VBOn i Sup
-- statement:
--   The Model Nefness construction uses the is VBOn i Sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/M2ModelOfCurveBound.lean#L41-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/M2ModelOfCurveBound.lean#L41-L79

import Mathlib
import Definitions.hex_ed.hex_d5.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CurveSemiAbelianConjecture
import Definitions.hex_81.hex_15.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_SeparableFormGroupElementFixesUniquePositiveLine
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_5a.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FunctionFieldModelExistsStatement
import Definitions.hex_57.hex_95.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CurveThroughCoordinatesStatement
import Definitions.hex_d0.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CurveLieEigenDecompositionStatement
import Definitions.hex_00.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_NefThresholdGapConditionStatement
import Definitions.hex_99.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FunctionFieldDegreeEqStatement
import Definitions.hex_0e.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CurveLieLatticeDegreeStatement
import Definitions.hex_48.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FunctionFieldCurveExistsStatement
import Definitions.hex_7a.hex_51.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CurveLatticeDegreeFormulaStatement
import Definitions.hex_59.hex_99.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CurveDegreeUniqueStatement
import Definitions.hex_65.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SplitCharactersUnramifiedStatement
import Definitions.hex_cf.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeEigenVectorBundle
import Definitions.hex_03.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenspaceDecompositionInternalStatement
import Definitions.hex_82.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieOmegaLatticeVectorBundleStatement
import Definitions.hex_fa.hex_23.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteProjectiveStatement
import Definitions.hex_cd.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeStableUnderAction
import Definitions.hex_f5.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsUnitIffUnitAt
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_f8.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueAct
import Definitions.hex_ce.hex_83.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_M2ModelOfCurveBound
import Theorems.hex_c1.hex_59.Thm_P2M_GroundTheory_Global_firstInequality__66e81aacc9f0
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_e2.hex_e7.Thm_P2M_UpperTheory_Reformulated_B_ExistsValuationSubLeOne_exists_valuation_sub_le_one__2c694883c8a0
import Theorems.hex_80.hex_4f.Thm_P2M_UpperTheory_Reformulated_B_FrechetDerivEvaluation_hasFDerivAt_eval__c9547fbfe4f6
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_05.hex_d2.Thm_P2M_UpperTheory_Reformulated_B_Qi28_exists_extend__36ded2848554

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Conj.ModelNefness
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}

theorem GlobalTheory.CompanionTheory.Ar.Conj.ModelNefness.isVBOn_iSup {E : Type} [AddCommGroup E] [Module Ω E] {I : Type} [Fintype I]
    (L : I → Lat ξ E) (T : Set (Cpt ξ)) (r : I → ℕ) (V : I → Submodule Ω E) (hV : iSupIndep V)
    (hL : ∀ s, (L s).IsVBOn T (r s) (V s)) :
    Lat.IsVBOn (ξ := ξ) (fun q => ⨆ s, L s q) T (∑ s, r s) (⨆ s, V s) := by sorry
