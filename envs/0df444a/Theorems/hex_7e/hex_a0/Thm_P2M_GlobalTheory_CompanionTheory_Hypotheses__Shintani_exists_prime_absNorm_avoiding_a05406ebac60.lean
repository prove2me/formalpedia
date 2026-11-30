-- Prove2me | Theorems.hex_7e.hex_a0.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_exists_prime_absNorm_avoiding_a05406ebac60
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_exists_prime_absNorm_avoiding_a05406ebac60
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:15:00.086172+00:00
-- url     : https://prove2.me/theorems/7ea0fc4b-b936-4f41-bc47-21a291873813
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani exists prime abs Norm avoiding a05406ebac60: P2 M Global Theory Companion Theory Hypotheses  Shintani exists prime abs Norm avoiding a05406ebac
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani exists prime abs Norm avoiding a05406ebac60 construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani exists prime abs Norm avoiding a05406ebac60 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsPrimeDegreeOneAvoiding.lean#L90-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsPrimeDegreeOneAvoiding.lean#L90-L119

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_82.hex_7f.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SchwartzBilinear_LargePrimeDivisors
import Definitions.hex_c1.hex_50.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsPrimeDegreeOneAvoiding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
open Polynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_exists_prime_absNorm_avoiding_a05406ebac60 : ∀ (F : Type) [Field F] [NumberField F] (𝔣 : Ideal (𝓞 F)), 𝔣 ≠ ⊥ →
    ∀ (W : Finset (𝓞 F)) (B : ℕ), (∀ x ∈ W, x ≠ 0) →
    ∃ 𝔠 : Ideal (𝓞 F), 𝔠.IsPrime ∧ (Ideal.absNorm 𝔠).Prime ∧ B < Ideal.absNorm 𝔠 ∧ 𝔠 ⊔ 𝔣 = ⊤ ∧ ∀ x ∈ W, x ∉ 𝔠 := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«exists_prime_absNorm_avoiding» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_exists_prime_absNorm_avoiding_a05406ebac60
