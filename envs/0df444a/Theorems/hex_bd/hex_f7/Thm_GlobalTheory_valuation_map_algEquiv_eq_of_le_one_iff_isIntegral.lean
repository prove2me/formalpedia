-- Prove2me | Theorems.hex_bd.hex_f7.Thm_GlobalTheory_valuation_map_algEquiv_eq_of_le_one_iff_isIntegral
-- name    : GlobalTheory.valuation_map_algEquiv_eq_of_le_one_iff_isIntegral
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:43:29.279697+00:00
-- url     : https://prove2.me/theorems/bdf75597-e57c-4527-a591-4365d3bdeb59
-- title:
--   Global Theory: valuation map alg Equiv eq of le one iff is Integral
-- statement:
--   The Global Theory construction uses the valuation map alg Equiv eq of le one iff is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ValuationMapAlgEquivEqOfLeOneIffIsIntegral.lean#L6-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ValuationMapAlgEquivEqOfLeOneIffIsIntegral.lean#L6-L71

import Mathlib
import Definitions.hex_8b.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationMapAlgEquivEqOfLeOneIffIsIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal TensorProduct
open GlobalTheory

theorem GlobalTheory.valuation_map_algEquiv_eq_of_le_one_iff_isIntegral (R Ω : Type) [CommRing R] [Nontrivial R]
    [Field Ω] [Algebra R Ω] [Algebra.IsAlgebraic R Ω]
    (hinj : Function.Injective (algebraMap R Ω)) (v : Valuation Ω ℝ≥0)
    (hv : ∀ x : Ω, v x ≤ 1 ↔ IsIntegral R x) (g : Ω ≃ₐ[R] Ω) (x : Ω) : v (g x) = v x := by sorry
