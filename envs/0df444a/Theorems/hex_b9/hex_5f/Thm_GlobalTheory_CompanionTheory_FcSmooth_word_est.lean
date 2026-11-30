-- Prove2me | Theorems.hex_b9.hex_5f.Thm_GlobalTheory_CompanionTheory_FcSmooth_word_est
-- name    : GlobalTheory.CompanionTheory.FcSmooth.word_est
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:15:59.957773+00:00
-- url     : https://prove2.me/theorems/b95fd3f1-b466-517d-b9d3-849445885942
-- title:
--   Fc Smooth: word est
-- statement:
--   The Fc Smooth construction uses the word est property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmoothOperatorFacts.lean#L35-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmoothOperatorFacts.lean#L35-L95

import Mathlib
import Definitions.hex_f0.hex_37.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_CalcSteps
import Definitions.hex_7a.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctionalCalculusJointCurve
import Definitions.hex_df.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SobolevOperatorFacts
import Definitions.hex_f5.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lap
import Definitions.hex_ba.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SobolevSpaceCompleteStatement
import Definitions.hex_aa.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightWordLaplacianPowerBoundStatement
import Definitions.hex_8b.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LaplacianCasimirRelationStatement
import Definitions.hex_b6.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LaplacianPowerCasimirBoundStatement
import Definitions.hex_78.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctionalCalculusOnSobolevStatement
import Definitions.hex_fd.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothOperatorFacts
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
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty ENNReal
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FcSmooth
variable {n : ℕ}
variable [MeasurableSpace (G n)] [BorelSpace (G n)] (μ : Measure (G n)) [μ.IsHaarMeasure] (E : KMod n)

theorem GlobalTheory.CompanionTheory.FcSmooth.word_est (hAE : AlgEst) (hL : LgFacts) (hU : Unimod) (hR : RCalc) (hC : CalcSteps)
    (h : C₀(ℝ, ℂ)) (hh : ∀ m : ℕ, ∃ h' : C₀(ℝ, ℂ), ∀ y, h' y = (y : ℂ) ^ m * h y) :
    haveI := FiniteDimensional.complete ℂ E.V
    ∀ (Ω : Msob μ E.V →ₗ[ℂ] Msob μ E.V) (T : Lp E.V 2 μ →L[ℂ] Lp E.V 2 μ) (F : FCalc (Lp E.V 2 μ) (Msob μ E.V) Ω T),
      (∀ (f : Mat n → E.V) (hf : cls μ f ∈ Msob μ E.V), Sob μ f → (Ω ⟨cls μ f, hf⟩ : Lp E.V 2 μ) = cls μ (Om f)) →
      ∀ w : List (Bool × Fin n × Fin n), ∃ C : ℝ, ∀ f f' : Mat n → E.V, IsSec E f' → Sob μ f' →
        cls μ f' = F.Φ h (cls μ f) → ‖cls μ (Rw w f')‖ ≤ C * ‖cls μ f‖ := by sorry
