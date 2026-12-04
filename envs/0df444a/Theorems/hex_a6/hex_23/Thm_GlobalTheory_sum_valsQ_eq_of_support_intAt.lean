-- Prove2me | Theorems.hex_a6.hex_23.Thm_GlobalTheory_sum_valsQ_eq_of_support_intAt
-- name    : GlobalTheory.sum_valsQ_eq_of_support_intAt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:39:06.29956+00:00
-- url     : https://prove2.me/theorems/a623e3aa-50d2-5b5f-91fa-adaa50a678e8
-- title:
--   Global Theory: sum vals Q eq of support int At
-- statement:
--   The Global Theory construction uses the sum vals Q eq of support int At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/PowDvdOfMulNatCastEqOfNotMemPrime.lean#L36-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/PowDvdOfMulNatCastEqOfNotMemPrime.lean#L36-L74

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_c8.hex_18.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PowDvdOfMulNatCastEqOfNotMemPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Col
open GlobalTheory

theorem GlobalTheory.sum_valsQ_eq_of_support_intAt : ∀ (E : Type) [Field E] [NumberField E] (P : HeightOneSpectrum (𝓞 E)), (qOf P).Prime → ∀ (K : Type) [Field K] (f : E → K) (A₀ : ℕ), (∀ a, f a ≠ 0 → IntAt P ((qOf P : E) ^ A₀ * a)) → ∀ A B : ℕ, A₀ ≤ A → ∑ a ∈ LocE.valsQ E (qOf P) A B, f a = ∑ a ∈ LocE.valsQ E (qOf P) A₀ B, f a := by sorry
