-- Prove2me | Theorems.hex_cb.hex_58.Thm_P2M_GlobalTheory_CompanionTheory_HCRep_ConvLap_uAction___eq_integral_convDeriv_5ad24e958ebe
-- name    : P2M_GlobalTheory_CompanionTheory_HCRep_ConvLap_uAction___eq_integral_convDeriv_5ad24e958ebe
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T17:48:31.683563+00:00
-- url     : https://prove2.me/theorems/cb581e21-e7c9-5c13-a36c-11f23da5421c
-- title:
--   P2 M Global Theory Companion Theory HCRep Conv Lap u Action   eq integral conv Deriv 5ad24e958ebe: P2 M Global Theory Companion Theory HCRep Conv Lap u Action   eq integral conv Deriv 5ad24e958ebe
-- statement:
--   The P2 M Global Theory Companion Theory HCRep Conv Lap u Action   eq integral conv Deriv 5ad24e958ebe construction uses the P2 M Global Theory Companion Theory HCRep Conv Lap u Action   eq integral conv Deriv 5ad24e958ebe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LaplacianMonicAnnihilatorMeasure.lean#L117-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LaplacianMonicAnnihilatorMeasure.lean#L117-L135

import Mathlib
import Definitions.hex_29.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspRapidDecaySiegelGL_ef5aadc944433f57
import Definitions.hex_6c.hex_a0.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsHeight
import Definitions.hex_a0.hex_0f.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_DecayUniform
import Definitions.hex_a7.hex_c8.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStable
import Definitions.hex_16.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmMemArchSmooth
import Definitions.hex_9a.hex_34.Def_Development_AutomorphicSpectrum_Proofs_HermitianForms_CasOfCapelliVec
import Definitions.hex_76.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OmegaOpCommLiB
import Definitions.hex_b1.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LaplacianMonicAnnihilatorMeasure
import Theorems.hex_86.hex_7e.Thm_GroundTheory_Automorphic_AutomorphicForm_IsSmoothKZ_uAction
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open NumberField GlobalTheory.CuspRep GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
open scoped NumberField.AdeleRing
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HCRep GlobalTheory.CompanionTheory.HCRep.ConvLap
open Set Filter Topology MeasureTheory
open AutomorphicForm
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_HCRep_ConvLap_uAction___eq_integral_convDeriv_5ad24e958ebe [MeasurableSpace (archGroup K n)]
    [BorelSpace (archGroup K n)] {μ : MeasureTheory.Measure (archGroup K n)} [μ.IsHaarMeasure]
    (ψ u : archSmooth K n) {κ : archGroup K n → ℂ}
    (hκ : (isExpLieAlgebra K n).IsSmoothFun κ) (hκc : HasCompactSupport κ)
    (hu : ∀ g, (u : AdelicGLn.AdelicGL K n → ℂ) g =
      ∫ y, (ψ : AdelicGLn.AdelicGL K n → ℂ) (g * infEmb K n y) * κ y ∂μ)
    (X : (isExpLieAlgebra K n).lieSubalgebra) (g : AdelicGLn.AdelicGL K n) :
    (uAction (UniversalEnvelopingAlgebra.ι ℝ X) u : AdelicGLn.AdelicGL K n → ℂ) g =
      ∫ y, (ψ : AdelicGLn.AdelicGL K n → ℂ) (g * infEmb K n y) *
        (isExpLieAlgebra K n).convDeriv ((isExpLieAlgebra K n).ofLie X) κ y ∂μ := by sorry

alias «GlobalTheory».«CompanionTheory».«HCRep».«ConvLap».«uAction_ι_eq_integral_convDeriv» := P2M_GlobalTheory_CompanionTheory_HCRep_ConvLap_uAction___eq_integral_convDeriv_5ad24e958ebe
