-- Prove2me | Theorems.hex_c0.hex_11.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__SdExist_selfDual_of_rich_bac569ee9cac
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__SdExist_selfDual_of_rich_bac569ee9cac
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:57:32.518737+00:00
-- url     : https://prove2.me/theorems/c011a3e9-cb64-5695-bc29-3f4420b2086b
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Sd Exist self Dual of rich bac569ee9cac: P2 M Global Theory Companion Theory Hypotheses  Sd Exist self Dual of rich bac569ee9cac
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Sd Exist self Dual of rich bac569ee9cac construction uses the P2 M Global Theory Companion Theory Hypotheses  Sd Exist self Dual of rich bac569ee9cac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsSelfDualForm.lean#L44-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsSelfDualForm.lean#L44-L143

import Mathlib
import Definitions.hex_b3.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsCovolOne
import Definitions.hex_54.hex_12.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsUnitScalingSelfdualAdelicMeasures
import Definitions.hex_91.hex_f1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SelfdualMeasureTwistBySymmetricAuto
import Definitions.hex_d8.hex_9c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SelfdualMeasureTransportEquiv
import Definitions.hex_1f.hex_42.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsTraceFormGramMatrixInBasis
import Definitions.hex_58.hex_a0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsUnipotentInvariantCompactlySupportedWeight
import Definitions.hex_3e.hex_96.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_ExistsEqAdelicCharMul
import Definitions.hex_9a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TamePartRight
import Definitions.hex_f8.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixAdelic
import Definitions.hex_ec.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsSelfDualForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.SdExist
open MeasureTheory Topology
variable {V : Type} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [SFinite μ]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__SdExist_selfDual_of_rich_bac569ee9cac (hμ : μ.IsAddHaarMeasure) [μ.IsNegInvariant] (χ : V → V → ℂ)
    (hχ : Continuous fun p : V × V => χ p.1 p.2) (hn : ∀ x y, ‖χ x y‖ = 1)
    (hs : ∀ x y, χ x y = χ y x) (S : Set (V → ℂ))
    (hS : ∀ g ∈ S, Integrable g μ ∧ Integrable (fun y => ∫ x, g x * χ x y ∂μ) μ ∧
      ∀ z, ∫ y, (∫ x, g x * χ x y ∂μ) * χ y z ∂μ = g (-z))
    (hR : ∀ z, ∀ U ∈ 𝓝 z, ∃ r : V → ℝ, Continuous r ∧ (∀ x, 0 ≤ r x) ∧ 0 < r z ∧
      (∀ x, r x ≠ 0 → x ∈ U) ∧ (fun x => (r x : ℂ)) ∈ S) :
    Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.SelfDual μ χ := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«SdExist».«selfDual_of_rich» := P2M_GlobalTheory_CompanionTheory_Hypotheses__SdExist_selfDual_of_rich_bac569ee9cac
