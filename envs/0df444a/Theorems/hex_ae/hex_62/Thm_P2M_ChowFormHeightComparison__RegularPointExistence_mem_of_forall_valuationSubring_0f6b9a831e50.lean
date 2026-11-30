-- Prove2me | Theorems.hex_ae.hex_62.Thm_P2M_ChowFormHeightComparison__RegularPointExistence_mem_of_forall_valuationSubring_0f6b9a831e50
-- name    : P2M_ChowFormHeightComparison__RegularPointExistence_mem_of_forall_valuationSubring_0f6b9a831e50
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:53:16.794363+00:00
-- url     : https://prove2.me/theorems/ae62181f-2a5b-5047-a184-242864e04712
-- title:
--   P2 M Chow Form Height Comparison  Regular Point Existence mem of forall valuation Subring 0f6b9a831e50: P2 M Chow Form Height Comparison  Regular Point Existence mem of forall valuation Subring 0f6b9a
-- statement:
--   The P2 M Chow Form Height Comparison  Regular Point Existence mem of forall valuation Subring 0f6b9a831e50 construction uses the P2 M Chow Form Height Comparison  Regular Point Existence mem of forall valuation Subring 0f6b9a831e50 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/MemOfForallValuationSubring.lean#L7-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/MemOfForallValuationSubring.lean#L7-L21

import Mathlib
import Definitions.hex_4a.hex_92.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_MemOfForallValuationSubring
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.RegularPointExistence

theorem P2M_ChowFormHeightComparison__RegularPointExistence_mem_of_forall_valuationSubring_0f6b9a831e50 {R F : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field F]
    [Algebra R F] [IsFractionRing R F] {x : F}
    (h : ∀ O : ValuationSubring F, (∀ r : R, algebraMap R F r ∈ O) → x ∈ O) : ∃ a : R, algebraMap R F a = x := by sorry

alias «ChowFormHeightComparison₂».«RegularPointExistence».«mem_of_forall_valuationSubring» := P2M_ChowFormHeightComparison__RegularPointExistence_mem_of_forall_valuationSubring_0f6b9a831e50
