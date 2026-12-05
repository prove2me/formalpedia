-- Prove2me | Theorems.hex_59.hex_f8.Thm_GlobalTheory_ValuationOfMemIff_not_injective_pow
-- name    : GlobalTheory.ValuationOfMemIff.not_injective_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:49:43.898001+00:00
-- url     : https://prove2.me/theorems/59f802d3-fb81-5229-aab6-f716b87ce6dc
-- title:
--   Valuation Of Mem Iff: not injective pow
-- statement:
--   The Valuation Of Mem Iff construction uses the not injective pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValuationEqOfMemIff.lean#L23-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValuationEqOfMemIff.lean#L23-L34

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

theorem GlobalTheory.ValuationOfMemIff.not_injective_pow {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]
    (σ : Ω ≃ₐ[E] Ω) (t : Ω) (ht : IsIntegral E t) :
    ¬ Function.Injective (fun k : ℕ => (σ ^ k) t) := by sorry
