-- Prove2me | Theorems.hex_59.hex_50.Thm_PositivityTheory_jumpWindows_lattice_open_last_entry
-- name    : PositivityTheory.jumpWindows.lattice_open_last_entry
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:36:20.822529+00:00
-- url     : https://prove2.me/theorems/59503a40-024b-5f68-af84-0f260ab7f8de
-- title:
--   jump Windows: lattice open last entry
-- statement:
--   The jump Windows construction uses the lattice open last entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/LatticeLastEntry.lean#L381-L525
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/LatticeLastEntry.lean#L381-L525

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Definitions.hex_a8.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsOpenKerFinIdele
import Definitions.hex_30.hex_14.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_LatticeLastEntry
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
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.jumpWindows
open LatticeLastEntry ValuativeRel

theorem PositivityTheory.jumpWindows.lattice_open_last_entry : MirabolicColumnBlock → S9 := by sorry
