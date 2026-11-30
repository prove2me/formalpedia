-- Prove2me | Theorems.hex_b5.hex_6c.Thm_GlobalTheory_T_exists_valuation_div_pow_eq_one_of_pow_eq_span
-- name    : GlobalTheory.T.exists_valuation_div_pow_eq_one_of_pow_eq_span
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:25:33.21625+00:00
-- url     : https://prove2.me/theorems/b56c7476-c169-41d4-8a53-a063846f7183
-- title:
--   T: exists valuation div pow eq one of pow eq span
-- statement:
--   The T construction uses the exists valuation div pow eq one of pow eq span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ValuationEqOneOfPowEqSpanStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ValuationEqOneOfPowEqSpanStatement.lean#L6-L7

import Mathlib
import Definitions.hex_2e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationEqOneOfPowEqSpan
import Definitions.hex_05.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFirstChernClassOfLineBundle
import Definitions.hex_e1.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationEqOneOfPowEqSpanStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.NeedB Polynomial
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_valuation_div_pow_eq_one_of_pow_eq_span : ∀ (E Ω R : Type) [Field E] [Field Ω] [Algebra E Ω] [CommRing R] [Algebra R E] (B : ValuationSubring Ω) (J : Submodule R E) (N : ℕ), 0 < N → (∀ x : R, algebraMap E Ω (algebraMap R E x) ∈ B) → ∀ w : E, w ≠ 0 → (J ^ N = Submodule.span R {w}) → ∃ c : E, c ≠ 0 ∧ B.valuation (algebraMap E Ω (w / c ^ N)) = 1 := by sorry
