-- Prove2me | Theorems.hex_79.hex_f4.Thm_GlobalTheory_ValuationOfMemIff_valuation_eq_of_mem_iff
-- name    : GlobalTheory.ValuationOfMemIff.valuation_eq_of_mem_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:50:08.709954+00:00
-- url     : https://prove2.me/theorems/79f47a6a-9780-5936-8805-628f1004a265
-- title:
--   Valuation Of Mem Iff: valuation eq of mem iff
-- statement:
--   The Valuation Of Mem Iff construction uses the valuation eq of mem iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValuationEqOfMemIff.lean#L36-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValuationEqOfMemIff.lean#L36-L73

import Mathlib
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_da.hex_d8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenCuspidalIff_7e75138a724f7143
import Definitions.hex_65.hex_72.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuationEqOfMemIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Pointwise
open GlobalTheory GlobalTheory.ValuationOfMemIff

theorem GlobalTheory.ValuationOfMemIff.valuation_eq_of_mem_iff {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]
    (A : ValuationSubring Ω) (σ : Ω ≃ₐ[E] Ω) (h : ∀ x, σ x ∈ A ↔ x ∈ A) (t : Ω)
    (ht : IsIntegral E t) : A.valuation (σ t) = A.valuation t := by sorry
