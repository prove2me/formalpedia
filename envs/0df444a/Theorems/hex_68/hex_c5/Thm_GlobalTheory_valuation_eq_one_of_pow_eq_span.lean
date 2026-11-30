-- Prove2me | Theorems.hex_68.hex_c5.Thm_GlobalTheory_valuation_eq_one_of_pow_eq_span
-- name    : GlobalTheory.valuation_eq_one_of_pow_eq_span
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:43:05.363457+00:00
-- url     : https://prove2.me/theorems/68c5cb0a-2801-5dd6-b419-b5d5a3f5dd71
-- title:
--   Global Theory: valuation eq one of pow eq span
-- statement:
--   The Global Theory construction uses the valuation eq one of pow eq span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ValuationEqOneOfPowEqSpan.lean#L6-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ValuationEqOneOfPowEqSpan.lean#L6-L70

import Definitions.hex_05.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFirstChernClassOfLineBundle
import Definitions.hex_2e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationEqOneOfPowEqSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.NeedB Polynomial
open GlobalTheory

theorem GlobalTheory.valuation_eq_one_of_pow_eq_span :
    ∀ (E Ω R : Type) [Field E] [Field Ω] [Algebra E Ω] [CommRing R] [Algebra R E] (B : ValuationSubring Ω)
      (J : Submodule R E) (N : ℕ), 0 < N → (∀ x : R, algebraMap E Ω (algebraMap R E x) ∈ B) → ∀ w : E, w ≠ 0 →
      (J ^ N = Submodule.span R {w}) → ∃ c : E, c ≠ 0 ∧ B.valuation (algebraMap E Ω (w / c ^ N)) = 1 := by sorry
