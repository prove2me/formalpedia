-- Prove2me | Theorems.hex_76.hex_22.Thm_GlobalTheory_WeilAdmCM_weilAdmissible_of_heisenberg_unitary
-- name    : GlobalTheory.WeilAdmCM.weilAdmissible_of_heisenberg_unitary
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T01:08:25.831027+00:00
-- url     : https://prove2.me/theorems/76224231-bd03-5917-b148-63829767e1ad
-- title:
--   Weil Adm CM: weil Admissible of heisenberg unitary
-- statement:
--   The Weil Adm CM construction uses the weil Admissible of heisenberg unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilDatumTransportCmPreservesAdmissibleForms.lean#L111-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilDatumTransportCmPreservesAdmissibleForms.lean#L111-L170

import Mathlib
import Definitions.hex_24.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransportF
import Definitions.hex_5d.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedSpaceVecPairAsAdeles
import Definitions.hex_12.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergFixedInvariantOpenCompactCompactSuppor
import Definitions.hex_8f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCompactAnnihilatorFiniteAdelesStdChar
import Definitions.hex_01.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IteratedLineDerivMemWeylAlg
import Definitions.hex_ea.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicPureTensorFixedByOpenFiniteHeisenberg
import Definitions.hex_b7.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleLinearEquivMapsOpenFiniteSubgroupToOpen
import Definitions.hex_bf.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleLinearEquivRestrictsRealLinearEquivArchimed
import Definitions.hex_6e.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqFinsetSumPureTensorCosetIndicator
import Definitions.hex_ef.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarAdelicVectorsBoundsPureTensorsSlices
import Definitions.hex_a7.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivedActionIntertwinesOfGroupStatement
import Definitions.hex_d7.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousOfLieIntertwineL2Statement
import Definitions.hex_b3.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearModelArchimedeanSchroedingerStandardStatement
import Definitions.hex_58.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralSqCompContinuousLinearEquivMixedSpaceStatement
import Definitions.hex_d0.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardTraceAdelicAddCharFiniteRationalEqExpStatement
import Definitions.hex_a5.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAddCharArchimedeanEqExpNondegenerateStatement
import Definitions.hex_ab.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumTransportCmExtensionIsUnitaryOnStatement
import Definitions.hex_fc.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportedWeilDatumCMPreservesSchwartzHeisenberStatement
import Definitions.hex_5f.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumTransportCmPreservesAdmissibleForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix ENNReal Classical
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory GlobalTheory.WeilAdmCM
variable {F : Type} [Field F] [NumberField F]
open GlobalTheory.WeilAdm
set_option maxHeartbeats 1000000

theorem GlobalTheory.WeilAdmCM.weilAdmissible_of_heisenberg_unitary (ψ : AddChar (AF F) ℂ) (hψ : IsStd ψ) (κ : Type) [Fintype κ]
    (B : ((κ → AF F) × (κ → AF F)) ≃ₗ[AF F] ((κ → AF F) × (κ → AF F)))
    (O : Module.End ℂ ((κ → AF F) → ℂ))
    (hpres : ∀ φ ∈ GlobalTheory.WeilM.schA F κ, O φ ∈ GlobalTheory.WeilM.schA F κ)
    (himpl : ∀ w, ∀ φ ∈ GlobalTheory.WeilM.schA F κ, O (GlobalTheory.WeilM.schr ψ w φ) = GlobalTheory.WeilM.schr ψ (B w) (O φ))
    (hunit : ∀ μ : @Measure (κ → AF F) (borel _), @Measure.IsAddHaarMeasure _ _ _ (borel _) μ →
      ∀ φ ∈ GlobalTheory.WeilM.schA F κ, ∫⁻ x, ‖O φ x‖ₑ ^ 2 ∂μ = ∫⁻ x, ‖φ x‖ₑ ^ 2 ∂μ) :
    ∀ l ∈ (GlobalTheory.WeilM.adeleClass F).adm κ, l ∘ₗ O ∈ (GlobalTheory.WeilM.adeleClass F).adm κ := by sorry
