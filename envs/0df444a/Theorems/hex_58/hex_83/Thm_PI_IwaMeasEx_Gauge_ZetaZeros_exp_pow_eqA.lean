-- Prove2me | Theorems.hex_58.hex_83.Thm_PI_IwaMeasEx_Gauge_ZetaZeros_exp_pow_eqA
-- name    : PI.IwaMeasEx.Gauge.ZetaZeros.exp_pow_eqA
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T18:26:12.242019+00:00
-- url     : https://prove2.me/theorems/58839016-2c22-580b-9da9-fb9949d4f523
-- title:
--   Zeta Zeros: exp pow eq A
-- statement:
--   The Zeta Zeros construction uses the exp pow eq A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/NormExpSubOneSubLe.lean#L28-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/NormExpSubOneSubLe.lean#L28-L37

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

theorem PI.IwaMeasEx.Gauge.ZetaZeros.exp_pow_eqA (c : 𝔸) (j : ℕ) : NormedSpace.exp c ^ j = NormedSpace.exp (j • c) := by sorry
