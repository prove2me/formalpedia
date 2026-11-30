-- Prove2me | Theorems.hex_62.hex_35.Thm_P2M_GlobalTheory_T_exists_ideal_coprime_conj_mul_eq_spanSingleton__47462d18687b
-- name    : P2M_GlobalTheory_T_exists_ideal_coprime_conj_mul_eq_spanSingleton__47462d18687b
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:45:01.686125+00:00
-- url     : https://prove2.me/theorems/6235978f-130a-42b8-a2e2-176d99ed048e
-- title:
--   P2 M Global Theory T exists ideal coprime conj mul eq span Singleton  47462d18687b: P2 M Global Theory T exists ideal coprime conj mul eq span Singleton  47462d18687b
-- statement:
--   The P2 M Global Theory T exists ideal coprime conj mul eq span Singleton  47462d18687b construction uses the P2 M Global Theory T exists ideal coprime conj mul eq span Singleton  47462d18687b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsIdealCoprimeConjMulEqSpanSingletonStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsIdealCoprimeConjMulEqSpanSingletonStatement.lean#L6-L7

import Mathlib
import Definitions.hex_81.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIdealCoprimeConjMulEqSpanSingleton
import Definitions.hex_28.hex_e3.Def_Formalism_LocalRingCardinality_DataSpaces
import Definitions.hex_09.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIdealCoprimeConjMulEqSpanSingletonStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_ideal_coprime_conj_mul_eq_spanSingleton__47462d18687b : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E], Formalism.BasicNotions.CMData F E → ∀ (c : FractionalIdeal (nonZeroDivisors (𝓞 E)) E), c ≠ 0 → ∀ N : 𝓞 E, N ≠ 0 → ∃ P : Ideal (𝓞 E), P ≠ ⊥ ∧ P ⊔ P.comap (RingOfIntegers.mapRingHom (starRingEnd E)) = ⊤ ∧ (∃ t : 𝓞 E, ∃ p ∈ P, t * N + p = 1) ∧ ∃ α : E, (P : FractionalIdeal (nonZeroDivisors (𝓞 E)) E) * c = FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 E)) α := by sorry

alias «GlobalTheory».«T».«exists_ideal_coprime_conj_mul_eq_spanSingleton'» := P2M_GlobalTheory_T_exists_ideal_coprime_conj_mul_eq_spanSingleton__47462d18687b
