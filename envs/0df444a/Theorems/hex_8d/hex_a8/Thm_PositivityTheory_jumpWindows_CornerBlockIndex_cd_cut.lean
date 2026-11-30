-- Prove2me | Theorems.hex_8d.hex_a8.Thm_PositivityTheory_jumpWindows_CornerBlockIndex_cd_cut
-- name    : PositivityTheory.jumpWindows.CornerBlockIndex.cd_cut
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:34:56.377354+00:00
-- url     : https://prove2.me/theorems/8da852f3-e7b8-5087-99d6-4edef05a2823
-- title:
--   Corner Block Index: cd cut
-- statement:
--   The Corner Block Index construction uses the cd cut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/IntegralMem.lean#L70-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/IntegralMem.lean#L70-L93

import Definitions.hex_ae.hex_1f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_BlockIndexEqCornerIff
import Definitions.hex_09.hex_ee.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_IntegralMem
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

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
open PositivityTheory PositivityTheory.jumpWindows PositivityTheory.jumpWindows.CornerBlockIndex
variable {ι : Type} {a m : ℕ}
variable [Fintype ι]

theorem PositivityTheory.jumpWindows.CornerBlockIndex.cd_cut (hm : m + 1 < a) {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {ρ : GL (Fin a) (ι → ℂ) →* (X →L[ℂ] X)} {v : X} (hv : SmV ρ v) {η : V ι a m → ℂ}
    (hη : ContDiff ℝ ∞ η) (hs : tsupport η ⊆ O ι hm) :
    ContDiff ℝ ∞ (fun x => η x • orb ρ v (sI hm x)) := by sorry
