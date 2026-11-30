-- Prove2me | Theorems.hex_53.hex_10.Thm_GlobalTheory_T_pairSeqVerticalCycle_is_boundary_of_slices_exact
-- name    : GlobalTheory.T.pairSeqVerticalCycle_is_boundary_of_slices_exact
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:40:39.807646+00:00
-- url     : https://prove2.me/theorems/5310428c-fc18-54bb-9d6b-d47a350addf1
-- title:
--   T: pair Seq Vertical Cycle is boundary of slices exact
-- statement:
--   The T construction uses the pair Seq Vertical Cycle is boundary of slices exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/PairSeqVerticalCycleIsBoundaryOfSlicesExact.lean#L102-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/PairSeqVerticalCycleIsBoundaryOfSlicesExact.lean#L102-L104

import Mathlib
import Definitions.hex_3c.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LinkExactAff
import Definitions.hex_1b.hex_00.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_PairSeqVerticalCycleIsBoundaryOfSlicesExact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SeqCx
open GlobalTheory.SeqCx

theorem GlobalTheory.T.pairSeqVerticalCycle_is_boundary_of_slices_exact : ∀ (V W : Type) (D : Set (List V × List W)) (a b : ℕ), (∀ l : List V, l.length = a → (∃ w, (l, w) ∈ D) → ExactAt {w | (l, w) ∈ D} b) → ∀ x ∈ chains2 D a b, vbd V W x = 0 → ∃ y ∈ chains2 D a (b + 1), vbd V W y = x := by sorry
