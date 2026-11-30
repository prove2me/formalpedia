-- Prove2me | Theorems.hex_88.hex_de.Thm_GlobalTheory_BadShare_RxStep_edge_iff
-- name    : GlobalTheory.BadShare.RxStep.edge_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:27:33.976527+00:00
-- url     : https://prove2.me/theorems/88de9b38-3cc5-4e98-9272-5d07c90a35ec
-- title:
--   Rx Step: edge iff
-- statement:
--   The Rx Step construction uses the edge iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LevelDatumIdempotentRankLeRootExchange.lean#L78-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LevelDatumIdempotentRankLeRootExchange.lean#L78-L81

import Mathlib
import Definitions.hex_00.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StandardFiveNontrivial
import Definitions.hex_64.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RankLevelDatumIdempotentEqOfSameShapeStatement
import Definitions.hex_81.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubgroupCharacterIdempotentPropertiesStatement
import Definitions.hex_76.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LevelDatumSubgroupCharacterPropertiesStatement
import Definitions.hex_4f.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RepresentationRootSubgroupExchangeStatement
import Definitions.hex_53.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LevelDatumIdempotentRankLeRootExchange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Classical GlobalTheory.BadShare
noncomputable section
open GlobalTheory GlobalTheory.BadShare GlobalTheory.BadShare.RxStep
variable {g : ℕ} [Fact g.Prime] {N : ℕ}

theorem GlobalTheory.BadShare.RxStep.edge_iff (L : Lev g N) (h : L.sharp = true) (a b : Fin N) : L.Edge a b ↔
    (((b : ℕ) = a + 1 ∧ (a : ℕ) + 1 ≠ L.s ∧ ¬ (0 < L.k ∧ (a : ℕ) + 1 = L.s + L.k)) ∨
      ((a : ℕ) + 1 = L.s ∧ (b : ℕ) = L.s + L.k)) := by sorry
