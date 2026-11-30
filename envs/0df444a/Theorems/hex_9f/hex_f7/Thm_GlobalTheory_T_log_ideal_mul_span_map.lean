-- Prove2me | Theorems.hex_9f.hex_f7.Thm_GlobalTheory_T_log_ideal_mul_span_map
-- name    : GlobalTheory.T.log_ideal_mul_span_map
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:39:30.522656+00:00
-- url     : https://prove2.me/theorems/9ff7083b-e2e2-449a-8a39-2d88a2b98bab
-- title:
--   T: log ideal mul span map
-- statement:
--   The T construction uses the log ideal mul span map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/LogIdealMulSpanMapStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/LogIdealMulSpanMapStatement.lean#L7-L8

import Mathlib
import Definitions.hex_4e.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_LogIdealMulSpanMap
import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_d5.hex_53.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_LogIdealMulSpanMapStatement
import Theorems.hex_41.hex_7a.Thm_PositivityTheory_Xgf_log_ideal_mul_span_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.log_ideal_mul_span_map : ∀ (E : Type) [Field E] [NumberField E] (p : Nat.Primes) (j : 𝓞 E →+* ℂ_[p]), Function.Injective j → (∀ I J : Ideal (𝓞 E), I ≠ ⊥ → J ≠ ⊥ → logIdeal j (I * J) = logIdeal j I + logIdeal j J) ∧ (∀ a : 𝓞 E, logIdeal j (Ideal.span {a}) = Real.log ‖j a‖) ∧ ∀ e : 𝓞 E ≃+* 𝓞 E, ∀ I : Ideal (𝓞 E), logIdeal j (I.map (e : 𝓞 E →+* 𝓞 E)) = logIdeal (j.comp (e : 𝓞 E →+* 𝓞 E)) I := by sorry
