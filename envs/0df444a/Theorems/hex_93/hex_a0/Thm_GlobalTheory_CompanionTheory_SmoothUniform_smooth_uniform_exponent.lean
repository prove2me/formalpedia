-- Prove2me | Theorems.hex_93.hex_a0.Thm_GlobalTheory_CompanionTheory_SmoothUniform_smooth_uniform_exponent
-- name    : GlobalTheory.CompanionTheory.SmoothUniform.smooth_uniform_exponent
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:13:38.973488+00:00
-- url     : https://prove2.me/theorems/93a0460f-f668-57df-938d-a63f7239f42c
-- title:
--   Smooth Uniform: smooth uniform exponent
-- statement:
--   The Smooth Uniform construction uses the smooth uniform exponent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmoothUniformExponent.lean#L8-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmoothUniformExponent.lean#L8-L56

import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_a9.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothUniformExponent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' w'' t t' v u v' u' v'' u''
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SmoothUniform

theorem GlobalTheory.CompanionTheory.SmoothUniform.smooth_uniform_exponent : ∀ {R : Type} [CommRing R] (l : ℕ) [Fact l.Prime] (k : ℕ) {M : Type w} [AddCommGroup M] [Module R M] (ρ : Multiplicative (Fin k → ℤ_[l]) →* (M →ₗ[R] M)) (n : ℕ), (∀ x : M, ∃ a : ℕ, ∀ g : Fin k → ℤ_[l], ρ (Multiplicative.ofAdd ((l : ℤ_[l]) ^ a • g)) x = x) → ∀ f : LocallyConstant (Fin (n + 1) → Fin k → ℤ_[l]) M, ∃ a : ℕ, ∀ (g : Fin k → ℤ_[l]) (x : Fin (n + 1) → Fin k → ℤ_[l]), f (fun i => (l : ℤ_[l]) ^ a • g + x i) = f x ∧ ρ (Multiplicative.ofAdd ((l : ℤ_[l]) ^ a • g)) (f x) = f x := by sorry
