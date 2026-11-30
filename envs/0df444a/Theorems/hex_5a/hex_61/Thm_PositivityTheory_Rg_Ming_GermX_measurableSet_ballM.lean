-- Prove2me | Theorems.hex_5a.hex_61.Thm_PositivityTheory_Rg_Ming_GermX_measurableSet_ballM
-- name    : PositivityTheory.Rg.Ming.GermX.measurableSet_ballM
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T14:59:33.114409+00:00
-- url     : https://prove2.me/theorems/5a61937f-845e-45bd-9468-568391539ee5
-- title:
--   Germ X: measurable Set ball M
-- statement:
--   The Germ X construction uses the measurable Set ball M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PointAveraging/MinkowskiBalls/MeasurableSetBallM.lean#L59-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PointAveraging/MinkowskiBalls/MeasurableSetBallM.lean#L59-L62

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_fb.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_MeasurableSetBallM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL ValuativeRel PositivityTheory.Tls2.Ming3
open scoped Topology Pointwise
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Ming PositivityTheory.Rg.Ming.GermX
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n r : ℕ}

theorem PositivityTheory.Rg.Ming.GermX.measurableSet_ballM [MeasurableSpace k] [BorelSpace k] (c : kˣ) (x₀ : Matrix (Fin n) (Fin r) k) :
    MeasurableSet (ballM c x₀) := by sorry
