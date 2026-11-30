-- Prove2me | Theorems.hex_d9.hex_d6.Thm_ActuarialValuation_guaranteedDue_eq_whole_add_shortfall
-- name    : ActuarialValuation.guaranteedDue_eq_whole_add_shortfall
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-08T21:32:53.201295+00:00
-- url     : https://prove2.me/theorems/d9d6228b-5233-462c-995e-2fb3534bd7b5
-- title:
--   Guaranteed due eq whole add shortfall
-- statement:
--   States that the due guaranteed value equals the whole-life due value plus payments needed to cover the shortfall when survival ends before the guarantee is fulfilled.
--
--   **Mathematical statement**
--
--   $$
--   Z_{\mathrm{guaranteed,due}}=Z_{\mathrm{whole,due}}+\sum_{k=0}^{n-1}v^k\mathbf1_{\{K<k\}}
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

theorem guaranteedDue_eq_whole_add_shortfall {Ω : Type*} (K : Ω → ℕ) (v : ℝ) (n : ℕ) (ω : Ω)
    :
    guaranteedAnnuityDuePV K v n ω =
      wholeLifeAnnuityDuePV K v ω +
      (∑ k ∈ Finset.range n, if K ω < k then v ^ k else 0) := by sorry

end ActuarialValuation
