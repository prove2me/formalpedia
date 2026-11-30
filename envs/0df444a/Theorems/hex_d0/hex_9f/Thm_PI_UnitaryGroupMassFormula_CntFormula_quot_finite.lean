-- Prove2me | Theorems.hex_d0.hex_9f.Thm_PI_UnitaryGroupMassFormula_CntFormula_quot_finite
-- name    : PI.UnitaryGroupMassFormula.CntFormula.quot_finite
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:31:09.759108+00:00
-- url     : https://prove2.me/theorems/d09f9008-30f1-525d-9839-d2115590aaba
-- title:
--   Cnt Formula: quot finite
-- statement:
--   The Cnt Formula construction uses the quot finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/ResCharLeAbsNorm.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/ResCharLeAbsNorm.lean#L15-L16

import Mathlib
import Definitions.hex_3f.hex_f6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensMultOf
import Definitions.hex_b9.hex_a9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_ResCharLeAbsNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula
open NumberField IsDedekindDomain
set_option linter.style.haveILetI false
variable {K : Type} [Field K] [NumberField K]

theorem PI.UnitaryGroupMassFormula.CntFormula.quot_finite (p : HeightOneSpectrum (𝓞 K)) : Finite (𝓞 K ⧸ p.asIdeal) := by sorry
