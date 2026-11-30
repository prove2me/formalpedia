-- Prove2me | Theorems.hex_8b.hex_81.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InternalDirectSumCriteria_partsSum_iff_isInternal
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.InternalDirectSumCriteria.partsSum_iff_isInternal
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:01:59.46772+00:00
-- url     : https://prove2.me/theorems/8b810202-4776-4173-834c-68380fbe796d
-- title:
--   Internal Direct Sum Criteria: parts Sum iff is Internal
-- statement:
--   The Internal Direct Sum Criteria construction uses the parts Sum iff is Internal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ThetaLiftGeometry/InternalDirectSumOfParts.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ThetaLiftGeometry/InternalDirectSumOfParts.lean#L17-L20

import Mathlib
import Definitions.hex_d3.hex_78.Def_Formalism_LocalRingCardinality_Params
import Definitions.hex_32.hex_ce.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_InternalDirectSumOfParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.InternalDirectSumCriteria
open Formalism.BasicNotions
universe u v

theorem GlobalTheory.IndefiniteRowSideFullHecke.InternalDirectSumCriteria.partsSum_iff_isInternal (R : Ranks) {FT : Type u} [DecidableEq FT] (M : ℕ → Type v)
    [∀ j, AddCommGroup (M j)] [∀ j, Module ℂ (M j)] (part : ∀ j, FT → Submodule ℂ (M j)) :
    PartsSum R M part ↔ ∀ j : ℕ, 1 ≤ j → j ≤ R.m → DirectSum.IsInternal (part j) := by sorry
