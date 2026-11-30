-- Prove2me | Theorems.hex_7d.hex_eb.Thm_GlobalTheory_AlmostEt_mem_Fix_iff
-- name    : GlobalTheory.AlmostEt.mem_Fix_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T17:31:57.603903+00:00
-- url     : https://prove2.me/theorems/7debbd5c-5e09-5910-ae41-3f8e404a5fbc
-- title:
--   Almost Et: mem Fix iff
-- statement:
--   The Almost Et construction uses the mem Fix iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AlmostPurityOfNormalFiniteIndexSubgroup.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AlmostPurityOfNormalFiniteIndexSubgroup.lean#L10-L12

import Mathlib
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_55.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlmostPurityMovesIntegersOfNeOneStatement
import Definitions.hex_f1.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FixedFieldAlmostEtaleOfMovesIntegersStatement
import Definitions.hex_64.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlmostPurityOfNormalFiniteIndexSubgroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt
open scoped NNReal
open GlobalTheory GlobalTheory.AlmostEt

theorem GlobalTheory.AlmostEt.mem_Fix_iff {L : Type} [Field L] {G : Type} [Group G] [MulSemiringAction G L]
    (N : Subgroup G) (x : L) : x ∈ Fix L N ↔ ∀ h : G, h ∈ N → h • x = x := by sorry
