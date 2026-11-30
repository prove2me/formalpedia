-- Prove2me | Theorems.hex_65.hex_16.Thm_UpperTheory_Kd_K4_ml3
-- name    : UpperTheory.Kd.K4.ml3
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:03:09.766248+00:00
-- url     : https://prove2.me/theorems/6516e86a-1a93-50b0-b747-1f2286f04887
-- title:
--   K4: ml3
-- statement:
--   The K4 construction uses the ml3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/NormProducts/AdicEqZeroOfMemAll.lean#L118-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/NormProducts/AdicEqZeroOfMemAll.lean#L118-L222

import Definitions.hex_54.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ShCocOn
import Definitions.hex_d2.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Letter
import Definitions.hex_3a.hex_68.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_NormProducts_AdicEqZeroOfMemAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ
open scoped Topology

theorem UpperTheory.Kd.K4.ml3 :
    ∀ (l : ℕ) [Fact l.Prime] (B : Type) [AddCommGroup B] [Module ℤ_[l] B] [IsAdicComplete (idl l) B] (Γ : Type) [Group Γ] [TopologicalSpace Γ]
      (A : ℕ → Type) [∀ r, Group (A r)] [∀ r, Fintype (A r)] [∀ r, DecidableEq (A r)] (π : ∀ r, A (r + 1) →* A r) (κ : ∀ r, Γ →* A r)
      (σ : Γ →* Module.End ℤ_[l] B) (F : ∀ r : ℕ, ℕ → Γ → A r → B),
      (∀ r, Function.Surjective (π r)) → (∀ r s, π r (κ (r + 1) s) = κ r s) → (∀ r, IsLocallyConstant (κ r)) →
      (∀ (n : ℕ) b s, ∀ᶠ t in 𝓝 s, ∃ d, σ t b - σ s b = (l : ℤ_[l]) ^ n • d) →
      (∀ r n s x, ∀ᶠ t in 𝓝 s, ∃ d, F r n t x - F r n s x = (l : ℤ_[l]) ^ n • d) →
      (∀ r n s t x, ∃ d, F r n (s * t) x - (F r n s x + σ s (F r n t (x * κ r s))) = (l : ℤ_[l]) ^ n • d) →
      (∀ r n, ∃ b : A r → B, ∀ s x, ∃ d, F r (n + 1) s x - (F r n s x + (σ s (b (x * κ r s)) - b x)) = (l : ℤ_[l]) ^ n • d) →
      (∀ r n, ∃ b : A r → B, ∀ s x, ∃ d, GlobalTheory.KA.push (π r) (F (r + 1) n) s x - (F r n s x + (σ s (b (x * κ r s)) - b x)) = (l : ℤ_[l]) ^ n • d) →
      ∃ Y : ∀ r : ℕ, Γ → A r → B, (∀ r s t x, Y r (s * t) x = Y r s x + σ s (Y r t (x * κ r s))) ∧
        (∀ r (n : ℕ) s x, ∀ᶠ t in 𝓝 s, ∃ d, Y r t x - Y r s x = (l : ℤ_[l]) ^ n • d) ∧ (∀ r, Y r = GlobalTheory.KA.push (π r) (Y (r + 1))) ∧
        ∀ r n, ∃ b : A r → B, ∀ s x, ∃ d, Y r s x - (F r n s x + (σ s (b (x * κ r s)) - b x)) = (l : ℤ_[l]) ^ n • d := by sorry
