-- Prove2me | Theorems.hex_da.hex_ba.Thm_PositivityTheory_jumpWindows_LatticeLastEntry_sum_zero
-- name    : PositivityTheory.jumpWindows.LatticeLastEntry.sum_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:28:27.831454+00:00
-- url     : https://prove2.me/theorems/daba00e8-ea5b-5825-a7d0-a3b4099c001f
-- title:
--   Lattice Last Entry: sum zero
-- statement:
--   The Lattice Last Entry construction uses the sum zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/LatticeLastEntry.lean#L353-L376
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/LatticeLastEntry.lean#L353-L376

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

theorem PositivityTheory.jumpWindows.LatticeLastEntry.sum_zero {G : Type} [AddCommGroup G] (L L0 : AddSubgroup G) [Fintype (L ⧸ L0.addSubgroupOf L)]
    (f : G → ℂ) (hadd : ∀ x y, f (x + y) = f x * f y) (h0 : ∀ y ∈ L0, f y = 1) (y1 : G) (hy1 : y1 ∈ L)
    (hf1 : f y1 ≠ 1) : ∑ q : L ⧸ L0.addSubgroupOf L, f ((Quotient.out q : L) : G) = 0 := by sorry
