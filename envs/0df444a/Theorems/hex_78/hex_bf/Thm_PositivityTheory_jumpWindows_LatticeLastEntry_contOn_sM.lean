-- Prove2me | Theorems.hex_78.hex_bf.Thm_PositivityTheory_jumpWindows_LatticeLastEntry_contOn_sM
-- name    : PositivityTheory.jumpWindows.LatticeLastEntry.contOn_sM
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:26:43.376227+00:00
-- url     : https://prove2.me/theorems/78bf4c59-6dbc-552a-8a46-4d4d9dc14e79
-- title:
--   Lattice Last Entry: cont On s M
-- statement:
--   The Lattice Last Entry construction uses the cont On s M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/LatticeLastEntry.lean#L217-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/LatticeLastEntry.lean#L217-L240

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
variable {F : Type} [Field F] {a m : ℕ}

theorem PositivityTheory.jumpWindows.LatticeLastEntry.contOn_sM [TopologicalSpace F] [IsTopologicalDivisionRing F] (hk : m + 1 < a) :
    ContinuousOn (sM hk) {ξ : UnipotentBlockColumnIndex a (m + 1) (m + 1) → F | ξ (t0 hk) ≠ 0} := by sorry
