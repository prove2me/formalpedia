-- Prove2me | Theorems.hex_af.hex_d6.Thm_PositivityTheory_jumpWindows_LatticeLastEntry_isOpen_lat
-- name    : PositivityTheory.jumpWindows.LatticeLastEntry.isOpen_lat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:27:01.938877+00:00
-- url     : https://prove2.me/theorems/afd62260-d3d5-53ca-a9bf-de2a5e668cb6
-- title:
--   Lattice Last Entry: is Open lat
-- statement:
--   The Lattice Last Entry construction uses the is Open lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/LatticeLastEntry.lean#L299-L304
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/LatticeLastEntry.lean#L299-L304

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
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {ι : Type} [Fintype ι]

theorem PositivityTheory.jumpWindows.LatticeLastEntry.isOpen_lat {γ : ValueGroupWithZero F} (hγ : γ ≠ 0) : IsOpen ((lat γ : AddSubgroup (ι → F)) : Set (ι → F)) := by sorry
