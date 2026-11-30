-- Prove2me | Theorems.hex_8c.hex_50.Thm_GeodesicSampledCurrent
-- name    : GeodesicSampledCurrent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T12:57:13.448895+00:00
-- url     : https://prove2.me/theorems/8c50154f-c844-5402-acfe-e40d93fd8c87
-- title:
--   Geodesic Sampled Current: Geodesic Sampled Current
-- statement:
--   The piecewise-geodesic sampling `γ^δ` of `γ` at scale `δ` (`curveSampling`) is no longer than
--   `γ`, and its current differs from that of `γ` by at most `Lip(f) · Lip(π) · δ · len(γ)`.
--
--   Source: https://github.com/Inspectordaniel/metric-surgery-lean/blob/91c2fc65884c9b284fdc6ba4071aa63c12ded471/Tablet/GeodesicSampledCurrent.lean#L13-L199
-- source:
--   https://github.com/Inspectordaniel/metric-surgery-lean/blob/91c2fc65884c9b284fdc6ba4071aa63c12ded471/Tablet/GeodesicSampledCurrent.lean#L13-L199

import Definitions.hex_98.hex_0d.Def_Tablet_curveSampling
import Definitions.hex_e1.hex_cf.Def_Tablet_curveCurrent
import Definitions.hex_1b.hex_4d.Def_Tablet_CurrentChordEstimate
import Definitions.hex_fe.hex_e9.Def_Tablet_CurrentConcatAdditive
import Definitions.hex_a2.hex_83.Def_Tablet_CurrentResolutionAdditive
import Definitions.hex_8d.hex_a1.Def_Tablet_CurveLipschitz
import Definitions.hex_33.hex_5e.Def_Tablet_RestrictCurrentFormula
import Definitions.hex_02.hex_64.Def_Tablet_curveRestrict
import Definitions.hex_57.hex_37.Def_Tablet_GeodesicSampledCurrent
import Theorems.hex_dc.hex_63.Thm_CurrentChordEstimate
import Theorems.hex_c2.hex_88.Thm_CurrentConcatAdditive
import Theorems.hex_38.hex_dd.Thm_CurrentResolutionAdditive
import Theorems.hex_5e.hex_c0.Thm_CurveLipschitz
import Theorems.hex_38.hex_4e.Thm_RestrictCurrentFormula

set_option autoImplicit false

theorem GeodesicSampledCurrent {E : Type*} [MetricSpace E] (GP : GeodesicPairing E) (γ : Curve E)
    (δ : ℝ) (hδ0 : 0 < δ) (hδlen : δ < γ.len) (ω : Form1 E) :
    (curveSampling GP γ δ hδ0 hδlen).len ≤ γ.len ∧
      |curveCurrent (curveSampling GP γ δ hδ0 hδlen) ω - curveCurrent γ ω|
        ≤ (ω.fLip : ℝ) * (ω.piLip : ℝ) * δ * γ.len := by sorry
