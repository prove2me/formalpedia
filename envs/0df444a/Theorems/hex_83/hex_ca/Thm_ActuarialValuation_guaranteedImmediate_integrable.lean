-- Prove2me | Theorems.hex_83.hex_ca.Thm_ActuarialValuation_guaranteedImmediate_integrable
-- name    : ActuarialValuation.guaranteedImmediate_integrable
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-08T21:41:53.778928+00:00
-- url     : https://prove2.me/theorems/83ca5c5b-43e4-497d-8a49-e4a115a65b0e
-- title:
--   Guaranteed immediate integrable
-- statement:
--   States the corresponding integrability result for the immediate guaranteed present value under the same stated assumptions.
--
--   **Mathematical statement**
--
--   $$
--   0\le v<1\implies Z_{\mathrm{guaranteed,immediate}}\in L^1(P)
--   $$
-- source:
--   Derived from Life Contingencies §3.3.4, equations (3.19)-(3.20), together with §3.1.1, equations (3.3), (3.5)-(3.6); https://openacttextdev.github.io/LifeCon/C-SimpleBenefit.html

import Mathlib
import Definitions.hex_54.hex_83.Def_actuarial_wholeLifeAnnuityDuePV
import Definitions.hex_f6.hex_c0.Def_actuarial_wholeLifeAnnuityImmediatePV
import Definitions.hex_5e.hex_53.Def_actuarial_deferredAnnuityDuePV
import Definitions.hex_43.hex_0e.Def_actuarial_deferredAnnuityImmediatePV
import Definitions.hex_47.hex_ab.Def_actuarial_curtateSurvivalEvent
import Definitions.hex_fa.hex_ae.Def_actuarial_annuityCertainDuePV
import Definitions.hex_f5.hex_6d.Def_actuarial_annuityCertainImmediatePV
import Definitions.hex_d9.hex_0d.Def_actuarial_guaranteedAnnuityDuePV
import Definitions.hex_b3.hex_b4.Def_actuarial_guaranteedAnnuityImmediatePV
open MeasureTheory

namespace ActuarialValuation

theorem guaranteedImmediate_integrable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (K : Ω → ℕ) (hK : Measurable K)
    (v : ℝ) (hv0 : 0 ≤ v) (hv1 : v < 1) (n : ℕ)
    :
    Integrable (guaranteedAnnuityImmediatePV K v n) P := by sorry

end ActuarialValuation
