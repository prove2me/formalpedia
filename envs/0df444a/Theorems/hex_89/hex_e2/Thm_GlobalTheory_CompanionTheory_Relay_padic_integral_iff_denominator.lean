-- Prove2me | Theorems.hex_89.hex_e2.Thm_GlobalTheory_CompanionTheory_Relay_padic_integral_iff_denominator
-- name    : GlobalTheory.CompanionTheory.Relay.padic_integral_iff_denominator
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:56:56.89767+00:00
-- url     : https://prove2.me/theorems/89e23593-f848-511f-9714-56a4e82dbdb0
-- title:
--   Relay: padic integral iff denominator
-- statement:
--   The Relay construction uses the padic integral iff denominator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/PadicIntegralIffDenominator.lean#L70-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/PadicIntegralIffDenominator.lean#L70-L159

import Mathlib
import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_25.hex_35.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_PadicIntegralIffDenominator
import Definitions.hex_ab.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PadicIntegralIffDenominator
import Theorems.hex_24.hex_62.Thm_PositivityTheory_Xgf_padic_integral_iff_denominator

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
set_option maxHeartbeats 1000000

theorem GlobalTheory.CompanionTheory.Relay.padic_integral_iff_denominator : ∀ (E : Type) [Field E] [NumberField E] (p : Nat.Primes) (x : E), ((∀ j : E →+* ℂ_[p], ‖j x‖ ≤ 1) ↔ ∃ (n : ℕ) (a : 𝓞 E), ¬ (p : ℕ) ∣ n ∧ (n : E) * x = a) := by sorry
