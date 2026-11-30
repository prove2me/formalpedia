-- Prove2me | Theorems.hex_aa.hex_07.Thm_GlobalTheory_T_valuation_algEquiv_apply_eq_of_le_one_iff_isIntegral
-- name    : GlobalTheory.T.valuation_algEquiv_apply_eq_of_le_one_iff_isIntegral
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:38:05.597812+00:00
-- url     : https://prove2.me/theorems/aa073c52-37bc-43ee-943b-9d7f41b1fa29
-- title:
--   T: valuation alg Equiv apply eq of le one iff is Integral
-- statement:
--   The T construction uses the valuation alg Equiv apply eq of le one iff is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ValuationMapAlgEquivEqOfLeOneIffIsIntegralStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ValuationMapAlgEquivEqOfLeOneIffIsIntegralStatement.lean#L6-L7

import Mathlib
import Definitions.hex_8b.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationMapAlgEquivEqOfLeOneIffIsIntegral
import Mathlib
import Definitions.hex_26.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationMapAlgEquivEqOfLeOneIffIsIntegralStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.valuation_algEquiv_apply_eq_of_le_one_iff_isIntegral : ∀ (R Ω : Type) [CommRing R] [Nontrivial R] [Field Ω] [Algebra R Ω] [Algebra.IsAlgebraic R Ω], Function.Injective (algebraMap R Ω) → ∀ v : Valuation Ω ℝ≥0, (∀ x : Ω, v x ≤ 1 ↔ IsIntegral R x) → ∀ (g : Ω ≃ₐ[R] Ω) (x : Ω), v (g x) = v x := by sorry
