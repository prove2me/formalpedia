-- Prove2me | Theorems.hex_62.hex_5e.Thm_GlobalTheory_KZ_SSPotBr_lift_pot
-- name    : GlobalTheory.KZ.SSPotBr.lift_pot
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T22:58:56.170848+00:00
-- url     : https://prove2.me/theorems/625eb63c-d6e6-5d3f-8f11-74f7eb300e50
-- title:
--   SSPot Br: lift pot
-- statement:
--   The SSPot Br construction uses the lift pot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SemisimplePotentialsAtNewformEigensystem.lean#L67-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SemisimplePotentialsAtNewformEigensystem.lean#L67-L95

import Mathlib
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_9e.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LiftApplyOfMemAdmissibleSubalgebra
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_45.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsJointGenEigenspaceIdempotentPolyStatement
import Definitions.hex_be.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerShimuraCocyclesGammaOneGammaZeroFiniteDimStatement
import Definitions.hex_02.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PotentialCocycleDehomogenisedLawsStatement
import Definitions.hex_ad.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeSumPotentialsCocycleEqStatement
import Definitions.hex_50.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ChosenDiamondMatrixLetterOperatorsCosetSumsStatement
import Definitions.hex_90.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeDiamondCommuteModCoboundariesGamma1Gamma0Statement
import Definitions.hex_02.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeSemisimpleGeneralisedEigenNewformGamma1GammStatement
import Definitions.hex_7a.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorOnCocycleMapsCocycleCoboundaryConjStatement
import Definitions.hex_38.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeDoubleCosetRepsGammaOneGammaZeroLevelStatement
import Definitions.hex_d8.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PolyDegreeSlashActionRightActionPropertiesStatement
import Definitions.hex_de.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SemisimplePotentialsAtNewformEigensystem
import Theorems.hex_8b.hex_0d.Thm_Formalism_L2_Th1_A_CubeR_lift
import Theorems.hex_fa.hex_fc.Thm_GlobalTheory_GLq_LabelModel_lift
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_6d.hex_1c.Thm_GlobalTheory_SelObstruction_IsConn_lift
import Theorems.hex_2b.hex_19.Thm_GlobalTheory_SignedHC_InCoset_lift
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.KZ GlobalTheory.KZ.H3 Matrix
open scoped MatrixGroups
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.SSPotBr

theorem GlobalTheory.KZ.SSPotBr.lift_pot (N l w : ℕ) (hN : 5 ≤ N) (hl : l.Prime) (hlN : ¬ l ∣ N) {P : FreeAlgebra ℂ Letter}
    (hP : P ∈ admissibleLettersSubalgebra ℂ N l) :
    ∀ F ∈ Pot ℂ w (Gam N l), FreeAlgebra.lift ℂ (opL ℂ N l) P F ∈ Pot ℂ w (Gam N l) ∧
      cocP (GlobalTheory.HeckeFamilyMatrices.Lev N l) (FreeAlgebra.lift ℂ (opL ℂ N l) P F) =
        FreeAlgebra.lift ℂ (opZ N l w) P (cocP (GlobalTheory.HeckeFamilyMatrices.Lev N l) F) := by sorry
