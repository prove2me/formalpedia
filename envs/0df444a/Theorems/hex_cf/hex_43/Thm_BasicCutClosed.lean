-- Prove2me | Theorems.hex_cf.hex_43.Thm_BasicCutClosed
-- name    : BasicCutClosed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T13:07:59.166311+00:00
-- url     : https://prove2.me/theorems/cf431185-1d31-4c8b-9e82-4b02bbfc2dfb
-- title:
--   Basic Cut Closed: Basic Cut Closed
-- statement:
--   Both outputs of `BasicCut γ t t'` (for `t ≠ t'`) are closed, piecewise-geodesic curves,
--   provided `γ` itself is closed and piecewise-geodesic (paper.tex lines 581-583).
--
--   Source: https://github.com/Inspectordaniel/metric-surgery-lean/blob/91c2fc65884c9b284fdc6ba4071aa63c12ded471/Tablet/BasicCutClosed.lean#L20-L98
-- source:
--   https://github.com/Inspectordaniel/metric-surgery-lean/blob/91c2fc65884c9b284fdc6ba4071aa63c12ded471/Tablet/BasicCutClosed.lean#L20-L98

import Definitions.hex_33.hex_b7.Def_Tablet_BasicCut
import Definitions.hex_e7.hex_b5.Def_Tablet_curveArc
import Definitions.hex_fe.hex_8c.Def_Tablet_ArcGeodesicResolution
import Definitions.hex_a1.hex_69.Def_Tablet_BasicCutDiscardedResolutionGeneral
import Definitions.hex_3e.hex_c5.Def_Tablet_CurveConcatEndpoints
import Definitions.hex_78.hex_04.Def_Tablet_IsPiecewiseGeodesic
import Definitions.hex_0a.hex_98.Def_Tablet_IsGeodesicResolution
import Definitions.hex_d7.hex_c0.Def_Tablet_IsGeodesicOn
import Definitions.hex_02.hex_64.Def_Tablet_curveRestrict
import Definitions.hex_31.hex_de.Def_Tablet_curveWrapRestrict
import Definitions.hex_89.hex_f5.Def_Tablet_curveConcat
import Definitions.hex_a5.hex_eb.Def_Tablet_GeodesicPairing
import Definitions.hex_fd.hex_d4.Def_Tablet_IsClosedCurve
import Definitions.hex_35.hex_12.Def_Tablet_BasicCutClosed
import Theorems.hex_4c.hex_f4.Thm_ArcGeodesicResolution
import Theorems.hex_83.hex_ec.Thm_BasicCutDiscardedResolutionGeneral
import Theorems.hex_3c.hex_fc.Thm_CurveConcatEndpoints

set_option autoImplicit false
open Set

theorem BasicCutClosed {E : Type*} [MetricSpace E] (GP : GeodesicPairing E) (γ : Curve E)
    (hclosed : IsClosedCurve γ) (hpg : IsPiecewiseGeodesic γ) (t t' : ℝ)
    (ht0 : 0 ≤ t) (htlen : t ≤ γ.len) (ht'0 : 0 ≤ t') (ht'len : t' ≤ γ.len) (hne : t ≠ t') :
    IsClosedCurve (BasicCut GP γ hclosed t t' ht0 htlen ht'0 ht'len).1 ∧
      IsPiecewiseGeodesic (BasicCut GP γ hclosed t t' ht0 htlen ht'0 ht'len).1 ∧
      IsClosedCurve (BasicCut GP γ hclosed t t' ht0 htlen ht'0 ht'len).2 ∧
      IsPiecewiseGeodesic (BasicCut GP γ hclosed t t' ht0 htlen ht'0 ht'len).2 := by sorry
