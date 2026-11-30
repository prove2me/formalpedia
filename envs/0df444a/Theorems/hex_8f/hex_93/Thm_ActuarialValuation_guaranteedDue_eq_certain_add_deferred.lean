-- Prove2me | Theorems.hex_8f.hex_93.Thm_ActuarialValuation_guaranteedDue_eq_certain_add_deferred
-- name    : ActuarialValuation.guaranteedDue_eq_certain_add_deferred
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-08T21:31:36.975829+00:00
-- url     : https://prove2.me/theorems/8f939781-78b4-4fa7-a499-4f4116b2502e
-- title:
--   Guaranteed due eq certain add deferred
-- statement:
--   States that the due guaranteed annuity value splits into the certain due value and the deferred due value.
--
--   **Mathematical statement**
--
--   $$
--   Z_{\mathrm{guaranteed,due}}=Z_{\mathrm{certain,due}}+Z_{\mathrm{deferred,due}}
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

theorem guaranteedDue_eq_certain_add_deferred {Ω : Type*} (K : Ω → ℕ) (v : ℝ) (n : ℕ) (ω : Ω)
    :
    guaranteedAnnuityDuePV K v n ω =
      annuityCertainDuePV v n + deferredAnnuityDuePV K v n ω := by sorry

end ActuarialValuation
