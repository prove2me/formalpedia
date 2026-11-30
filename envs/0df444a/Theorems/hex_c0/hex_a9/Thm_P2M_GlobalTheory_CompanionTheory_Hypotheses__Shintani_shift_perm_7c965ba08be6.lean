-- Prove2me | Theorems.hex_c0.hex_a9.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_shift_perm_7c965ba08be6
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_shift_perm_7c965ba08be6
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:10:06.032041+00:00
-- url     : https://prove2.me/theorems/c0a95de5-e004-584d-8918-af03ad5e4552
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani shift perm 7c965ba08be6: P2 M Global Theory Companion Theory Hypotheses  Shintani shift perm 7c965ba08be6
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani shift perm 7c965ba08be6 construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani shift perm 7c965ba08be6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/RayClassPrimeMultiplicationPermutation.lean#L19-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/RayClassPrimeMultiplicationPermutation.lean#L19-L55

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_83.hex_80.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_RayClassPrimeMultiplicationPermutation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_shift_perm_7c965ba08be6 (F : Type) [Field F] [NumberField F] (𝔣 𝔠 : Ideal (𝓞 F)) (S : Finset (Ideal (𝓞 F))) (_h𝔣 : 𝔣 ≠ ⊥)
    (_hp : 𝔠.IsPrime) (h0 : 𝔠 ≠ ⊥) (hs : 𝔠 ⊔ 𝔣 = ⊤)
    (hS : ∀ a ∈ S, CoprimeTo F 𝔣 a) (hu : ∀ a ∈ S, ∀ b ∈ S, RayRel F 𝔣 a b → a = b)
    (hr : ∀ I, CoprimeTo F 𝔣 I → ∃ a ∈ S, RayRel F 𝔣 I a) :
    ∃ τ : Equiv.Perm S, ∀ c : S,
      ∃ e : {I : Ideal (𝓞 F) // CoprimeTo F 𝔣 I ∧ RayRel F 𝔣 I (τ c).1} ≃
          {I : Ideal (𝓞 F) // (CoprimeTo F 𝔣 I ∧ RayRel F 𝔣 I c.1) ∧ I ≤ 𝔠},
        ∀ J, (e J).1 = 𝔠 * J.1 := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«shift_perm» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_shift_perm_7c965ba08be6
