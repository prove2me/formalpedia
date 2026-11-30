-- Prove2me | Theorems.hex_90.hex_4f.Thm_ReciprocityTheory_AnForm_P_TailBoundAlt_mInt_lower
-- name    : ReciprocityTheory.AnForm.P.TailBoundAlt.mInt_lower
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:34:18.585243+00:00
-- url     : https://prove2.me/theorems/904f9eef-053f-5867-96cd-0794a0d390d9
-- title:
--   Tail Bound Alt: m Int lower
-- statement:
--   The Tail Bound Alt construction uses the m Int lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/TailBoundA.lean#L309-L325
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/TailBoundA.lean#L309-L325

import Definitions.hex_3c.hex_fa.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCut
import Definitions.hex_f9.hex_78.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PLLocalStatement
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_c1.hex_8d.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_SNCAtlas
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_7d.hex_bb.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeInhab
import Definitions.hex_52.hex_50.Def_ReciprocityTheory_AnalyticForms_LeviForms_PullDominateStatement
import Definitions.hex_56.hex_8e.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftB
import Definitions.hex_1c.hex_8d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBoundA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P
open Filter Topology MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas
open scoped ContDiff
noncomputable section
open ReciprocityTheory.AnForm.P.TailBoundAlt

theorem ReciprocityTheory.AnForm.P.TailBoundAlt.mInt_lower {d : ℕ} {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (B : FinHolAtlas d Y) (Ψ : Fin d → LocPot Y) (hΨ : ∀ i, IsPotential B (Ψ i))
    (hΨp : ∀ i, IsPsh B (Ψ i)) (g : Y → ℝ) (hg : Continuous g) (a : ℝ) (hga : ∀ y, -a ≤ g y) :
    -a * mInt B Ψ (fun _ => 1) ≤ mInt B Ψ g := by sorry
