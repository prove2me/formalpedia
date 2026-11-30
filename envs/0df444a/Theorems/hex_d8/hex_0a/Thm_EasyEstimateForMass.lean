-- Prove2me | Theorems.hex_d8.hex_0a.Thm_EasyEstimateForMass
-- name    : EasyEstimateForMass
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T12:59:31.427134+00:00
-- url     : https://prove2.me/theorems/d80aacf3-6220-5958-9f24-896e7c1fd69f
-- title:
--   Easy Estimate For Mass: Easy Estimate For Mass
-- statement:
--   The Easy Estimate For Mass construction uses the Easy Estimate For Mass property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Inspectordaniel/metric-surgery-lean/blob/91c2fc65884c9b284fdc6ba4071aa63c12ded471/Tablet/EasyEstimateForMass.lean#L10-L91
-- source:
--   https://github.com/Inspectordaniel/metric-surgery-lean/blob/91c2fc65884c9b284fdc6ba4071aa63c12ded471/Tablet/EasyEstimateForMass.lean#L10-L91

import Definitions.hex_6a.hex_f1.Def_Tablet_massOfFunctional
import Definitions.hex_4c.hex_c2.Def_Tablet_curveMeasure
import Definitions.hex_e1.hex_cf.Def_Tablet_curveCurrent
import Definitions.hex_8d.hex_a1.Def_Tablet_CurveLipschitz
import Definitions.hex_21.hex_ae.Def_Tablet_CurveCurrentBound
import Definitions.hex_b7.hex_cc.Def_Tablet_EasyEstimateForMass
import Theorems.hex_32.hex_b2.Thm_CurveCurrentBound
import Theorems.hex_5e.hex_c0.Thm_CurveLipschitz

set_option autoImplicit false
open MeasureTheory ENNReal

theorem EasyEstimateForMass {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (γ : Curve E) :
    IsAdmissible (curveCurrent γ) (curveMeasure γ) ∧
      massOfFunctional (curveCurrent γ) ≤ ENNReal.ofReal γ.len := by sorry
