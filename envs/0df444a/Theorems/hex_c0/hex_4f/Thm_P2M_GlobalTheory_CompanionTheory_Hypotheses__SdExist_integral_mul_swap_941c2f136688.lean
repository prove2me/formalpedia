-- Prove2me | Theorems.hex_c0.hex_4f.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__SdExist_integral_mul_swap_941c2f136688
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__SdExist_integral_mul_swap_941c2f136688
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:57:37.520514+00:00
-- url     : https://prove2.me/theorems/c04f2bfd-b21e-5aed-a1bf-81566430651b
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Sd Exist integral mul swap 941c2f136688: P2 M Global Theory Companion Theory Hypotheses  Sd Exist integral mul swap 941c2f136688
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Sd Exist integral mul swap 941c2f136688 construction uses the P2 M Global Theory Companion Theory Hypotheses  Sd Exist integral mul swap 941c2f136688 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsSelfDualForm.lean#L23-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsSelfDualForm.lean#L23-L42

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
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__SdExist_integral_mul_swap_941c2f136688 (χ : V → V → ℂ) (hχ : Continuous fun p : V × V => χ p.1 p.2)
    (hn : ∀ x y, ‖χ x y‖ = 1) {f g : V → ℂ} (hf : Integrable f μ) (hg : Integrable g μ) :
    ∫ y, (∫ x, f x * χ x y ∂μ) * g y ∂μ = ∫ x, f x * ∫ y, g y * χ x y ∂μ ∂μ := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«SdExist».«integral_mul_swap» := P2M_GlobalTheory_CompanionTheory_Hypotheses__SdExist_integral_mul_swap_941c2f136688
