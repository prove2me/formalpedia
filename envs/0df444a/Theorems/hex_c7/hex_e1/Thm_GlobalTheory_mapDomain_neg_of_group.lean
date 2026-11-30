-- Prove2me | Theorems.hex_c7.hex_e1.Thm_GlobalTheory_mapDomain_neg_of_group
-- name    : GlobalTheory.mapDomain_neg_of_group
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:36:36.497815+00:00
-- url     : https://prove2.me/theorems/c7e16dd1-0fe4-463c-a9fd-733d83c7da9f
-- title:
--   Global Theory: map Domain neg of group
-- statement:
--   The Global Theory construction uses the map Domain neg of group property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapDomainRelationLiftCommutingSquare.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapDomainRelationLiftCommutingSquare.lean#L13-L15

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

theorem GlobalTheory.mapDomain_neg_of_group {α β : Type} {M : Type*} [AddCommGroup M] (f : α → β)
    (x : α →₀ M) : Finsupp.mapDomain f (-x) = -Finsupp.mapDomain f x := by sorry
