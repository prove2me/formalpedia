-- Prove2me | Theorems.hex_73.hex_2e.Thm_P2M_PI_IwaMeasEx_Gauge_ZetaZeros_norm_pow_sub_pow_le__c36e19503d4e
-- name    : P2M_PI_IwaMeasEx_Gauge_ZetaZeros_norm_pow_sub_pow_le__c36e19503d4e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T18:26:10.981104+00:00
-- url     : https://prove2.me/theorems/732e589d-178d-5793-9a00-cdf759da9d2a
-- title:
--   P2 M PI Iwa Meas Ex Gauge Zeta Zeros norm pow sub pow le  c36e19503d4e: P2 M PI Iwa Meas Ex Gauge Zeta Zeros norm pow sub pow le  c36e19503d4e
-- statement:
--   The P2 M PI Iwa Meas Ex Gauge Zeta Zeros norm pow sub pow le  c36e19503d4e construction uses the P2 M PI Iwa Meas Ex Gauge Zeta Zeros norm pow sub pow le  c36e19503d4e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/NormExpSubOneSubLe.lean#L61-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/NormExpSubOneSubLe.lean#L61-L83

import Definitions.hex_7e.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_RiemHaarOfSteps
import Definitions.hex_c9.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_NormExpSubOneSubLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.Gauge PI.IwaMeasEx.Gauge.ZetaZeros
open Filter Topology Formalism.MainNotions.S
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [NormOneClass 𝔸]

theorem P2M_PI_IwaMeasEx_Gauge_ZetaZeros_norm_pow_sub_pow_le__c36e19503d4e (S T : 𝔸) {M : ℝ} (hM : 0 ≤ M) (hS : ‖S‖ ≤ M) (hT : ‖T‖ ≤ M) (k : ℕ) :
    ‖S ^ (k + 1) - T ^ (k + 1)‖ ≤ ((k : ℝ) + 1) * M ^ k * ‖S - T‖ := by sorry

alias «PI».«IwaMeasEx».«Gauge».«ZetaZeros».«norm_pow_sub_pow_le'» := P2M_PI_IwaMeasEx_Gauge_ZetaZeros_norm_pow_sub_pow_le__c36e19503d4e
