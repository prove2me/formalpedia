-- Prove2me | Theorems.hex_c6.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoJ_TL_add
-- name    : ReciprocityTheory.ChartRestriction.G.AR.Up.OntoJ.TL_add
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:02:51.096809+00:00
-- url     : https://prove2.me/theorems/c6e665ad-c568-590f-bb32-5abb4031b13f
-- title:
--   Onto J: TL add
-- statement:
--   The Onto J construction uses the TL add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/UpperBounds/OntoStatementPfJ.lean#L38-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/UpperBounds/OntoStatementPfJ.lean#L38-L41

import Definitions.hex_0b.hex_25.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfI
import Definitions.hex_50.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfJ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up
open NumberField Complex Matrix Topology Filter MeasureTheory Set ReciprocityTheory.ChartRestriction.G.FD
  ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates ReciprocityTheory.ChartRestriction.G.AR.Up.OntoB ReciprocityTheory.ChartRestriction.G.AR.Up.OntoH
  ReciprocityTheory.ChartRestriction.G.AR.Up.OntoI
open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace
noncomputable section
open ReciprocityTheory.ChartRestriction.G.AR.Up.OntoJ
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable {α : Type*} [MeasurableSpace α] {ν : Measure α}

theorem ReciprocityTheory.ChartRestriction.G.AR.Up.OntoJ.TL_add {f g : α → ℂ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    TL ν (f + g) = TL ν f + TL ν g := by sorry
