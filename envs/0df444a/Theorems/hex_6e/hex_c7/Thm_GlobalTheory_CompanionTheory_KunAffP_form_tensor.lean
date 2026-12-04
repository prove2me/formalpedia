-- Prove2me | Theorems.hex_6e.hex_c7.Thm_GlobalTheory_CompanionTheory_KunAffP_form_tensor
-- name    : GlobalTheory.CompanionTheory.KunAffP.form_tensor
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T11:00:57.921398+00:00
-- url     : https://prove2.me/theorems/6ec7db4f-0bb5-5e3e-ac64-bc6966c8b2f2
-- title:
--   Kun Aff P: form tensor
-- statement:
--   The Kun Aff P construction uses the form tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EtaleMapRight.lean#L317-L334
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EtaleMapRight.lean#L317-L334

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_c2.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinitePartLePreimageOfClosedFibreSubset
import Definitions.hex_dd.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EtaleMapRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Onto CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KunAffP
universe u₁ u₂ u₃ u₄ u₅

theorem GlobalTheory.CompanionTheory.KunAffP.form_tensor (hL : FormLaws) {K A B C : Type} [CommRing K] [CommRing A] [CommRing B] [CommRing C] [Algebra K A] [Algebra K B]
    [Algebra K C] (ψ : TensorProduct K A B ≃ₐ[K] C) (φ₁ : A →ₐ[K] C) (φ₂ : B →ₐ[K] C) (hψ : ∀ x y, ψ (x ⊗ₜ y) = φ₁ x * φ₂ y)
    {a a' c : ℕ} (τ : Fin c → Fin (a + a')) (g₀ : A) (g : Fin a → A) (k₀ : B) (k : Fin a' → B) :
    omMap ψ.toAlgHom c (form K (g₀ ⊗ₜ k₀) (Fin.append (fun j => g j ⊗ₜ (1 : B)) (fun j => (1 : A) ⊗ₜ k j) ∘ τ)) =
      form K (φ₁ g₀ * φ₂ k₀) (Fin.append (fun j => φ₁ (g j)) (fun j => φ₂ (k j)) ∘ τ) := by sorry
