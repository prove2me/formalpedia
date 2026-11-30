-- Prove2me | Theorems.hex_ab.hex_ec.Thm_PositivityTheory_jumpWindows_LatticeLastEntry_rowOf_one
-- name    : PositivityTheory.jumpWindows.LatticeLastEntry.rowOf_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:28:21.918208+00:00
-- url     : https://prove2.me/theorems/abece399-c091-575a-b555-8839164e7849
-- title:
--   Lattice Last Entry: row Of one
-- statement:
--   The Lattice Last Entry construction uses the row Of one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/LatticeLastEntry.lean#L73-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/LatticeLastEntry.lean#L73-L86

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
open PositivityTheory.jumpWindows.LatticeLastEntry
open ValuativeRel
variable {R : Type} [CommRing R] {a m : ℕ}

theorem PositivityTheory.jumpWindows.LatticeLastEntry.rowOf_one (hk : m + 1 < a) : rowOf hk (1 : GL (Fin a) R) = Pi.single (t0 hk) 1 := by sorry
