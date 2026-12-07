-- Prove2me | Theorems.hex_d4.hex_cc.Thm_GlobalTheory_CompanionTheory_SiegelFrame_eis_from_U
-- name    : GlobalTheory.CompanionTheory.SiegelFrame.eis_from_U
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T20:55:19.886436+00:00
-- url     : https://prove2.me/theorems/d4cc5504-cf40-5526-9027-cbf9ce997ee2
-- title:
--   Siegel Frame: eis from U
-- statement:
--   The Siegel Frame construction uses the eis from U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SiegelEisensteinMultiplicativity.lean#L215-L343
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SiegelEisensteinMultiplicativity.lean#L215-L343

import Definitions.hex_b0.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousFrameEquivSymm
import Definitions.hex_3f.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinSeriesConvergent
import Definitions.hex_d7.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousDerivFamily
import Definitions.hex_8e.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteKTypeDecompositionStatement
import Definitions.hex_ea.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardCompactFrameEquivStatement
import Definitions.hex_c3.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicIffFrameParabolicStatement
import Definitions.hex_59.hex_32.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockDetParabolicFrameStatement
import Definitions.hex_9b.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelEisensteinMultiplicativity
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelFrame
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.RgEis
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} {Y : Spc F E n}

theorem GlobalTheory.CompanionTheory.SiegelFrame.eis_from_U (hSec : SecLaw) (hWL : WallLaw) {U : Type} [Group U] [TopologicalSpace U] [IsTopologicalGroup U] [T2Space U]
    [LocallyCompactSpace U] (Φ : G2 σ Y ≃* U) (hΦ : Continuous Φ)
    (Γ' K' P' : Subgroup U) (c' : U → ℂ) (η : U → ℝ) (hKc : IsCompact (K' : Set U)) (hP : IsPar Γ' K' P' c') (hη : IsHt Γ' K' P' η)
    (hW : AllRep K' fun ρ => HasWall Γ' K' P' P' c' η η (fun g => (n : ℝ) * η g) ρ)
    (K : Subgroup (G2 σ Y)) (a : G2 σ Y → ℝ) (χ : Chr F E) (s₁ : ℂ) (f : G2 σ Y → ℂ) (hf : IsSec K χ s₁ f)
    (hΓ : ∀ x, x ∈ rat2 σ Y ↔ Φ x ∈ Γ') (hKK : ∀ x, x ∈ K ↔ Φ x ∈ K') (hPP : ∀ x, x ∈ par2 σ Y ↔ Φ x ∈ P')
    (hIP : ∀ x, (∃ t, IsPar x t) ↔ Φ x ∈ P') (hH : ∀ x, 0 < a x ∧ η (Φ x) = Real.log (a x))
    (hΦs : Continuous Φ.symm)
    (hval : ∀ p t, IsPar p t → c' (Φ p) = (χ (Matrix.GeneralLinearGroup.det t) : ℂ) ∧
      a p = (GlobalTheory.Doubling.absE F E (Matrix.GeneralLinearGroup.det t) : ℝ))
    (hGod : ∃ σ₀ : ℝ, ∀ σ' : ℝ, σ₀ < σ' → ∃ (C : ℝ) (N : ℕ), ∀ x : G2 σ Y,
        ∑' q : Cos (par2 σ Y) (rat2 σ Y), a ((Quotient.out q).1 * x) ^ σ' ≤ C * (ht2 x : ℝ) ^ N) :
    ∃ (A : ℂ → ℂ) (H : ℂ → modFun σ Y) (t : ℝ), Differentiable ℂ A ∧ (∃ z, A z ≠ 0) ∧
        (∀ μ, IsGrowForm μ → Differentiable ℂ (fun s => μ (H s))) ∧
        ∀ s : ℂ, t < s.re → ∀ x, HasSum (fun q => A s * eisTerm (flat a f s₁ s) x q) ((H s).1 x) := by sorry
