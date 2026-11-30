-- Prove2me | Theorems.hex_82.hex_01.Thm_GlobalTheory_T_exists_prime_degree_one_avoiding
-- name    : GlobalTheory.T.exists_prime_degree_one_avoiding
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:31:26.313915+00:00
-- url     : https://prove2.me/theorems/8201d88d-666e-5747-af84-8403a1569f2d
-- title:
--   T: exists prime degree one avoiding
-- statement:
--   The T construction uses the exists prime degree one avoiding property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsPrimeDegreeOneAvoidingStatement.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsPrimeDegreeOneAvoidingStatement.lean#L8-L10

import Mathlib
import Definitions.hex_c1.hex_50.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsPrimeDegreeOneAvoiding
import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_6e.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsPrimeDegreeOneAvoidingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_prime_degree_one_avoiding : ∀ (F : Type) [Field F] [NumberField F] (𝔣 : Ideal (𝓞 F)), 𝔣 ≠ ⊥ → ∀ (W : Finset (𝓞 F)) (B : ℕ), (∀ x ∈ W, x ≠ 0) →
  ∃ 𝔠 : Ideal (𝓞 F), 𝔠.IsPrime ∧ (Ideal.absNorm 𝔠).Prime ∧ B < Ideal.absNorm 𝔠 ∧ 𝔠 ⊔ 𝔣 = ⊤ ∧ ∀ x ∈ W, x ∉ 𝔠 := by sorry
