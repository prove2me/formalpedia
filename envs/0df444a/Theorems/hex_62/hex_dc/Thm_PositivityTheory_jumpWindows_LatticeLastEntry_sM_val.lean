-- Prove2me | Theorems.hex_62.hex_dc.Thm_PositivityTheory_jumpWindows_LatticeLastEntry_sM_val
-- name    : PositivityTheory.jumpWindows.LatticeLastEntry.sM_val
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:31:18.545179+00:00
-- url     : https://prove2.me/theorems/62dca45e-4b13-5151-a937-46c452ed8f31
-- title:
--   Lattice Last Entry: s M val
-- statement:
--   The Lattice Last Entry construction uses the s M val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/LatticeLastEntry.lean#L138-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/LatticeLastEntry.lean#L138-L140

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

theorem PositivityTheory.jumpWindows.LatticeLastEntry.sM_val (hk : m + 1 < a) (ξ : UnipotentBlockColumnIndex a (m + 1) (m + 1) → F) (hξ : ξ (t0 hk) ≠ 0) :
    (sM hk ξ).val = sMat hk ξ := by sorry
