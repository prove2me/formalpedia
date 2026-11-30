-- Prove2me | Theorems.hex_65.hex_9b.Thm_PI_SSE_th_deriv
-- name    : PI.SSE.th_deriv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T08:20:37.445183+00:00
-- url     : https://prove2.me/theorems/659bed26-4c81-49c3-8448-568bffba43bd
-- title:
--   SSE: th deriv
-- statement:
--   The SSE construction uses the th deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ThetaSeriesExistence/ThetaA.lean#L69-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ThetaSeriesExistence/ThetaA.lean#L69-L80

import Mathlib
import Definitions.hex_0a.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ThetaSeriesExistence_ThetaDerivNe
import Definitions.hex_8a.hex_08.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ThetaSeriesExistence_Development
import Definitions.hex_bb.hex_4c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ThetaSeriesExistence_ThetaA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Complex
open PI PI.SSE

theorem PI.SSE.th_deriv (τ : ℂ) (hτ : 0 < τ.im) : deriv (th τ) 0 = jacobiTheta₂' (1 / 2 + τ / 2) τ := by sorry
