-- Prove2me | Theorems.hex_87.hex_3d.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_rayRel_of_mul_left_6e0ffa6b1f14
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_rayRel_of_mul_left_6e0ffa6b1f14
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:09:57.179125+00:00
-- url     : https://prove2.me/theorems/873d7a79-7b12-5ba1-a64a-307dd499494b
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani ray Rel of mul left 6e0ffa6b1f14: P2 M Global Theory Companion Theory Hypotheses  Shintani ray Rel of mul left 6e0ffa6b1f14
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani ray Rel of mul left 6e0ffa6b1f14 construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani ray Rel of mul left 6e0ffa6b1f14 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/RayClassPrimeMultiplicationPermutation.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/RayClassPrimeMultiplicationPermutation.lean#L13-L17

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_rayRel_of_mul_left_6e0ffa6b1f14 {F : Type} [Field F] [NumberField F] {𝔣 𝔠 I J : Ideal (𝓞 F)} (h𝔠 : 𝔠 ≠ ⊥)
    (h : RayRel F 𝔣 (𝔠 * I) (𝔠 * J)) : RayRel F 𝔣 I J := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«rayRel_of_mul_left» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_rayRel_of_mul_left_6e0ffa6b1f14
