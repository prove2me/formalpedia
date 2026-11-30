-- Prove2me | Theorems.hex_4d.hex_c7.Thm_GlobalTheory_Up_PoleValue_rhF_eq
-- name    : GlobalTheory.Up.PoleValue.rhF_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:46:56.122378+00:00
-- url     : https://prove2.me/theorems/4dc7cf3c-243d-4e6f-b433-db6d5ce54281
-- title:
--   Pole Value: rh F eq
-- statement:
--   The Pole Value construction uses the rh F eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/ExistsMixedProj.lean#L68-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/ExistsMixedProj.lean#L68-L72

import Mathlib
import Definitions.hex_5d.hex_05.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_FreeBallIffOfDimXEqZero
import Definitions.hex_2f.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ContinuousInvLeadingBlockEntry
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_74.hex_58.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_APrimeLoc
import Definitions.hex_1b.hex_c1.Def_ReciprocityTheory_L2DbarEstimates_NormFibrations_MvBlowup
import Definitions.hex_ea.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsMixedProj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.Up GlobalTheory.Up.PoleValue
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable {X : Data E r} {x0 x1 : Frame X.Ψ r}
open NumberField MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable {X : _root_.ReciprocityTheory.ChartRestriction.G.FD.Data E r} {x0 x1 : _root_.ReciprocityTheory.ChartRestriction.G.FD.Frame X.Ψ r}

theorem GlobalTheory.Up.PoleValue.rhF_eq (h0 : _root_.ReciprocityTheory.ChartRestriction.G.AR.Up.IsOrth X x0) (h1 : _root_.ReciprocityTheory.ChartRestriction.G.AR.Up.IsOrth X x1) :
    _root_.ReciprocityTheory.ChartRestriction.G.AR.Up.rhF X x1 = _root_.ReciprocityTheory.ChartRestriction.G.AR.Up.rhF X x0 := by sorry
