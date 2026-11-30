-- Prove2me | Theorems.hex_88.hex_16.Thm_PositivityTheory_Rg_Ming_GermX_om_one_left
-- name    : PositivityTheory.Rg.Ming.GermX.om_one_left
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:00:59.314983+00:00
-- url     : https://prove2.me/theorems/8816e3ec-02ac-5379-b0f5-3e93ceed7257
-- title:
--   Germ X: om one left
-- statement:
--   The Germ X construction uses the om one left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PointAveraging/MinkowskiBalls/MeasurableSetBallM.lean#L262-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PointAveraging/MinkowskiBalls/MeasurableSetBallM.lean#L262-L266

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
  [MeasurableSpace k] [BorelSpace k]
omit [MeasurableSpace k] [BorelSpace k]

theorem PositivityTheory.Rg.Ming.GermX.om_one_left {N M : ℕ} (μ : kˣ →* ℂˣ) (h : GL (Fin N) k)
    (hμ : μ (Matrix.GeneralLinearGroup.det h) = 1) (hn : nabs k (Matrix.GeneralLinearGroup.det h) = 1)
    (Φ : Matrix (Fin N) (Fin M) k → ℂ) (x : Matrix (Fin N) (Fin M) k) :
    om μ (1 : GL (Fin M) k) h Φ x = Φ ((h⁻¹ : GL (Fin N) k).val * x) := by sorry
