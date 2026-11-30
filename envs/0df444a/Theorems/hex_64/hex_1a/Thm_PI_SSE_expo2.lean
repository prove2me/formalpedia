-- Prove2me | Theorems.hex_64.hex_1a.Thm_PI_SSE_expo2
-- name    : PI.SSE.expo2
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T08:20:27.273106+00:00
-- url     : https://prove2.me/theorems/641a0f98-4f20-4cdf-88f2-360015a66b11
-- title:
--   SSE: expo2
-- statement:
--   The SSE construction uses the expo2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ThetaSeriesExistence/GenEqOf.lean#L18-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ThetaSeriesExistence/GenEqOf.lean#L18-L25

import Mathlib
import Definitions.hex_0a.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ThetaSeriesExistence_ThetaDerivNe
import Definitions.hex_8a.hex_08.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ThetaSeriesExistence_Development
import Definitions.hex_bb.hex_4c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ThetaSeriesExistence_ThetaA
import Definitions.hex_5d.hex_29.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ThetaSeriesExistence_GenEqOf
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

theorem PI.SSE.expo2 (v₁ v₂ p₁ p₂ A z : ℂ) (hv₁ : v₁ ≠ 0) (hA : A ≠ 0)
    (hI : I = (p₁ * v₂ - v₁ * p₂) / (2 * A)) :
    Real.pi * p₁ / (2 * A * v₁) * (z + v₂) ^ 2 +
        (-(Real.pi * I * (v₂ / v₁)) - 2 * Real.pi * I * (z / v₁)) =
      Real.pi * p₂ * (z + v₂ / 2) / A + Real.pi * p₁ / (2 * A * v₁) * z ^ 2 := by sorry
