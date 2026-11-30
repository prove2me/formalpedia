-- Prove2me | Theorems.hex_cb.hex_d1.Thm_GlobalTheory_CompanionTheory_GrpOnto_core
-- name    : GlobalTheory.CompanionTheory.GrpOnto.core
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:37:15.015175+00:00
-- url     : https://prove2.me/theorems/cbd13023-edcf-5149-80eb-488bf8f0750b
-- title:
--   Grp Onto: core
-- statement:
--   The Grp Onto construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousCochainCoordinateExtension.lean#L40-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousCochainCoordinateExtension.lean#L40-L168

import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_a9.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothUniformExponent
import Definitions.hex_6f.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousCochainCoordinateExtension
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GrpOnto

theorem GlobalTheory.CompanionTheory.GrpOnto.core {R : Type} [CommRing R] (l : ℕ) [Fact l.Prime] (k : ℕ) {M : Type w} [AddCommGroup M]
    [Module R M] (ρ : Multiplicative (Fin k → ℤ_[l]) →* (M →ₗ[R] M)) (n c : ℕ) (S : Set (Fin k))
    (i : Fin k) (hiS : i ∉ S) (hc : ∀ x : M, l ^ c • x = 0)
    (hsm : ∀ x : M, ∃ a : ℕ, ∀ g : Fin k → ℤ_[l], ρ (Multiplicative.ofAdd ((l : ℤ_[l]) ^ a • g)) x = x)
    (f : LocallyConstant (Fin (n + 1) → Fin k → ℤ_[l]) M)
    (hf : ∀ j ∈ S, ∀ x : Fin (n + 1) → Fin k → ℤ_[l],
      f (fun t => Pi.single j (1 : ℤ_[l]) + x t) = ρ (Multiplicative.ofAdd (Pi.single j 1)) (f x)) :
    ∃ g : LocallyConstant (Fin (n + 1) → Fin k → ℤ_[l]) M,
      (∀ j ∈ S, ∀ x : Fin (n + 1) → Fin k → ℤ_[l],
        g (fun t => Pi.single j (1 : ℤ_[l]) + x t) = ρ (Multiplicative.ofAdd (Pi.single j 1)) (g x)) ∧
      ∀ x : Fin (n + 1) → Fin k → ℤ_[l],
        ρ (Multiplicative.ofAdd (Pi.single i 1)) (g fun j => x j - Pi.single i 1) - g x = f x := by sorry
