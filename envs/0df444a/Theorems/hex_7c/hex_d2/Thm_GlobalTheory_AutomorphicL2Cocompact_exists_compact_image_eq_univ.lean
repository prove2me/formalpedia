-- Prove2me | Theorems.hex_7c.hex_d2.Thm_GlobalTheory_AutomorphicL2Cocompact_exists_compact_image_eq_univ
-- name    : GlobalTheory.AutomorphicL2Cocompact.exists_compact_image_eq_univ
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:28:39.665129+00:00
-- url     : https://prove2.me/theorems/7cd20183-b68e-54c0-a12a-b8e8db79493c
-- title:
--   Automorphic L2 Cocompact: exists compact image eq univ
-- statement:
--   The Automorphic L2 Cocompact construction uses the exists compact image eq univ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsCompactImageEqUniv.lean#L25-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsCompactImageEqUniv.lean#L25-L36

import Mathlib
import Definitions.hex_f4.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AestronglyMeasurableQuotMeasureIffLift
import Definitions.hex_3a.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompactImageEqUniv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.AutomorphicL2Unitary
open GlobalTheory GlobalTheory.AutomorphicL2Cocompact

theorem GlobalTheory.AutomorphicL2Cocompact.exists_compact_image_eq_univ {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] (Γ : Subgroup G) [CompactSpace (Quot Γ)] :
    ∃ C : Set G, IsCompact C ∧ mk Γ '' C = Set.univ := by sorry
