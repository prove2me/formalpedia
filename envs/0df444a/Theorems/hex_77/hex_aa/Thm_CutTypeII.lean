-- Prove2me | Theorems.hex_77.hex_aa.Thm_CutTypeII
-- name    : CutTypeII
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T13:18:54.003487+00:00
-- url     : https://prove2.me/theorems/77aa51cb-f519-4ff2-98ee-61df96af80f3
-- title:
--   Cut Type II: Cut Type II
-- statement:
--   Paper Lemma 3.9 (the Type II cut operation), existential form: for `0 < ε < 1`, `0 < δ`, and a
--   closed piecewise-geodesic curve `γ` that fails to be `(δ,ε,n)`-controlled, there exist closed
--   piecewise-geodesic curves `γ'` (kept) and `g` (discarded) with `[[γ]] = [[γ']] + [[g]]`, a Morrey
--   bound on `g`, length bounds on `γ'` and on the total length `γ'.len + g.len`, and a
--   subtraction-free small-edge-count bound `smallPieceCount γ' δ + n ≤ smallPieceCount γ δ`.
--
--   Source: https://github.com/Inspectordaniel/metric-surgery-lean/blob/91c2fc65884c9b284fdc6ba4071aa63c12ded471/Tablet/CutTypeII.lean#L23-L111
-- source:
--   https://github.com/Inspectordaniel/metric-surgery-lean/blob/91c2fc65884c9b284fdc6ba4071aa63c12ded471/Tablet/CutTypeII.lean#L23-L111

import Definitions.hex_33.hex_b7.Def_Tablet_BasicCut
import Definitions.hex_35.hex_12.Def_Tablet_BasicCutClosed
import Definitions.hex_9b.hex_ad.Def_Tablet_BasicCutCurrent
import Definitions.hex_5d.hex_64.Def_Tablet_BasicCutLength
import Definitions.hex_eb.hex_98.Def_Tablet_BasicCutDiscardedResolution
import Definitions.hex_7e.hex_cd.Def_Tablet_BasicCutResolutionAtBreakpoints
import Definitions.hex_ff.hex_ea.Def_Tablet_DeltaEpsNFailureAtBreakpoints
import Definitions.hex_ab.hex_22.Def_Tablet_C1SmallBall
import Definitions.hex_4c.hex_c2.Def_Tablet_curveMeasure
import Definitions.hex_e1.hex_cf.Def_Tablet_curveCurrent
import Definitions.hex_ea.hex_f5.Def_Tablet_smallPieceCount
import Definitions.hex_b0.hex_44.Def_Tablet_CutTypeII
import Theorems.hex_cf.hex_43.Thm_BasicCutClosed
import Theorems.hex_07.hex_82.Thm_BasicCutCurrent
import Theorems.hex_ac.hex_57.Thm_BasicCutDiscardedResolution
import Theorems.hex_98.hex_78.Thm_BasicCutLength
import Theorems.hex_d4.hex_75.Thm_BasicCutResolutionAtBreakpoints
import Theorems.hex_8e.hex_9e.Thm_C1SmallBall
import Theorems.hex_9d.hex_5b.Thm_DeltaEpsNFailureAtBreakpoints

set_option autoImplicit false
open Set ENNReal
set_option maxRecDepth 4000

theorem CutTypeII {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (GP : GeodesicPairing E) (γ : Curve E) (δ ε : ℝ) (n : ℕ)
    (hε : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ)
    (hclosed : IsClosedCurve γ) (hpg : IsPiecewiseGeodesic γ)
    (hfail : ¬ IsDeltaEpsN γ δ ε n) :
    ∃ γ' g : Curve E,
      (∀ ω : Form1 E, curveCurrent γ ω = curveCurrent γ' ω + curveCurrent g ω) ∧
      IsClosedCurve γ' ∧ IsPiecewiseGeodesic γ' ∧
      IsClosedCurve g ∧ IsPiecewiseGeodesic g ∧
      morreyNorm (curveMeasure g) ≤ ENNReal.ofReal (2 * ((n : ℝ) + 2 * ε⁻¹ + 2)) ∧
      γ'.len ≤ γ.len ∧
      γ'.len + g.len ≤ γ.len + 4 * ε⁻¹ * δ ∧
      smallPieceCount γ' δ + n ≤ smallPieceCount γ δ := by sorry
