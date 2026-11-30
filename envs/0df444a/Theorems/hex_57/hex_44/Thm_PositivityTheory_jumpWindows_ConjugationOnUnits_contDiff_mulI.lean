-- Prove2me | Theorems.hex_57.hex_44.Thm_PositivityTheory_jumpWindows_ConjugationOnUnits_contDiff_mulI
-- name    : PositivityTheory.jumpWindows.ConjugationOnUnits.contDiff_mulI
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:31:09.992181+00:00
-- url     : https://prove2.me/theorems/57440d28-c6cf-5720-9f8c-4f58a999e58f
-- title:
--   Conjugation On Units: cont Diff mul I
-- statement:
--   The Conjugation On Units construction uses the cont Diff mul I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/ConjugationOnUnits.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/ConjugationOnUnits.lean#L22-L26

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Definitions.hex_11.hex_4a.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_ConjugationOnUnits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GlobalTheory.CuspGeneric Topology
open scoped ContDiff
open PositivityTheory PositivityTheory.jumpWindows PositivityTheory.jumpWindows.ConjugationOnUnits
variable {ι : Type} [Fintype ι] {a : ℕ}

theorem PositivityTheory.jumpWindows.ConjugationOnUnits.contDiff_mulI : ContDiff ℝ ∞ (fun p : LieI ι a × LieI ι a => mulI p.1 p.2) := by sorry
