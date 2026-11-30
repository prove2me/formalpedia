-- Prove2me | Theorems.hex_94.hex_24.Thm_GlobalTheory_SubschemeIntegral_isPreirreducible_univ_of_cover
-- name    : GlobalTheory.SubschemeIntegral.isPreirreducible_univ_of_cover
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:05:49.030686+00:00
-- url     : https://prove2.me/theorems/9424e591-5a56-406e-85fd-c5e06eee0c0b
-- title:
--   Subscheme Integral: is Preirreducible univ of cover
-- statement:
--   The Subscheme Integral construction uses the is Preirreducible univ of cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegralOrIsEmptySubschemeOfPrimeCharts.lean#L7-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegralOrIsEmptySubschemeOfPrimeCharts.lean#L7-L17

import Mathlib
import Definitions.hex_a7.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralOrIsEmptySubschemeOfPrimeCharts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped TensorProduct
open GlobalTheory GlobalTheory.SubschemeIntegral

theorem GlobalTheory.SubschemeIntegral.isPreirreducible_univ_of_cover {X : Type*} [TopologicalSpace X] {ι : Type*} (U : ι → Set X)
    (hU : ∀ a, IsOpen (U a)) (hcov : ∀ x, ∃ a, x ∈ U a) (hirr : ∀ a, IsPreirreducible (U a))
    (hmeet : ∀ a b, (U a).Nonempty → (U b).Nonempty → (U a ∩ U b).Nonempty) :
    IsPreirreducible (Set.univ : Set X) := by sorry
