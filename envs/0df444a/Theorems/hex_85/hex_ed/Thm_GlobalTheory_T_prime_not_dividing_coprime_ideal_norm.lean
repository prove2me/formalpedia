-- Prove2me | Theorems.hex_85.hex_ed.Thm_GlobalTheory_T_prime_not_dividing_coprime_ideal_norm
-- name    : GlobalTheory.T.prime_not_dividing_coprime_ideal_norm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:37:53.210127+00:00
-- url     : https://prove2.me/theorems/85ed8b7a-2526-5e6a-ae50-9c2d465d6ff5
-- title:
--   T: prime not dividing coprime ideal norm
-- statement:
--   The T construction uses the prime not dividing coprime ideal norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PrimeNotDividingCoprimeIdealNormStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PrimeNotDividingCoprimeIdealNormStatement.lean#L8-L9

import Mathlib
import Definitions.hex_22.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PrimeNotDividingCoprimeIdealNorm
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_31.hex_15.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsAvoidOne
import Definitions.hex_f8.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialSum
import Definitions.hex_c2.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PrimeNotDividingCoprimeIdealNormStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.prime_not_dividing_coprime_ideal_norm : ∀ (F : Type) [Field F] [NumberField F] (l : ℕ), l.Prime → ∀ 𝔟 : Ideal (𝓞 F), 𝔟 ⊔ Ideal.span {(l : 𝓞 F)} = ⊤ → ¬ l ∣ Ideal.absNorm 𝔟 := by sorry
