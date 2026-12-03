-- Prove2me | Theorems.hex_a8.hex_35.Thm_PI_IwaMeasEx_Gauge_ZetaZeros_trotter_mat
-- name    : PI.IwaMeasEx.Gauge.ZetaZeros.trotter_mat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T18:26:13.670572+00:00
-- url     : https://prove2.me/theorems/a8355e3f-b2d6-5af0-9dcd-3cf6bb525dce
-- title:
--   Zeta Zeros: trotter mat
-- statement:
--   The Zeta Zeros construction uses the trotter mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/NormExpSubOneSubLe.lean#L210-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/NormExpSubOneSubLe.lean#L210-L213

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

theorem PI.IwaMeasEx.Gauge.ZetaZeros.trotter_mat {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    Tendsto (fun k : ℕ => (NormedSpace.exp ((k : ℝ)⁻¹ • A) * NormedSpace.exp ((k : ℝ)⁻¹ • B)) ^ k) atTop
      (𝓝 (NormedSpace.exp (A + B))) := by sorry
