-- Prove2me | Theorems.hex_a3.hex_23.Thm_GlobalTheory_mapDomain_apply_eq_sum_filter
-- name    : GlobalTheory.mapDomain_apply_eq_sum_filter
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:34:33.597314+00:00
-- url     : https://prove2.me/theorems/a3238438-7ab3-519d-9483-805ad85c48e8
-- title:
--   Global Theory: map Domain apply eq sum filter
-- statement:
--   The Global Theory construction uses the map Domain apply eq sum filter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapDomainRelationLiftCommutingSquare.lean#L5-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapDomainRelationLiftCommutingSquare.lean#L5-L11

import Mathlib
import Definitions.hex_1e.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapDomainRelationLiftCommutingSquare
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.mapDomain_apply_eq_sum_filter {α β : Type} {M : Type*} [AddCommMonoid M] (f : α → β)
    (x : α →₀ M) (b : β) [DecidableEq β] :
    (Finsupp.mapDomain f x) b = ∑ a ∈ x.support.filter (fun a => f a = b), x a := by sorry
