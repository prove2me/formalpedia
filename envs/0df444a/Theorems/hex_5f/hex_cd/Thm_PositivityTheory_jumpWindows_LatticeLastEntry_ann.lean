-- Prove2me | Theorems.hex_5f.hex_cd.Thm_PositivityTheory_jumpWindows_LatticeLastEntry_ann
-- name    : PositivityTheory.jumpWindows.LatticeLastEntry.ann
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:26:59.597127+00:00
-- url     : https://prove2.me/theorems/5fcd5f90-2b34-5d36-95ed-cef09bd4ab91
-- title:
--   Lattice Last Entry: ann
-- statement:
--   The Lattice Last Entry construction uses the ann property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/LatticeLastEntry.lean#L323-L349
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/LatticeLastEntry.lean#L323-L349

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

theorem PositivityTheory.jumpWindows.LatticeLastEntry.ann [DecidableEq ι] (χ : AddChar F ℂ) (x0 : F) (hx0 : χ x0 ≠ 1) (ε : F) (hε : ε ≠ 0)
    (Γ : ValueGroupWithZero F) (hΓ : valuation F (x0 / ε) ≤ Γ) (ζ : ι → F)
    (hζ : ∀ y ∈ (lat Γ : AddSubgroup (ι → F)), χ (dotp ζ y) = 1) : ζ ∈ (lat (valuation F ε) : AddSubgroup (ι → F)) := by sorry
