-- Prove2me | Theorems.hex_99.hex_c2.Thm_PI_UnitaryGroupMassFormula_CntFormula_resChar_le_absNorm
-- name    : PI.UnitaryGroupMassFormula.CntFormula.resChar_le_absNorm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:36:22.329936+00:00
-- url     : https://prove2.me/theorems/99c2c345-9c7b-48d4-a830-ad2398112952
-- title:
--   Cnt Formula: res Char le abs Norm
-- statement:
--   The Cnt Formula construction uses the res Char le abs Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/ResCharLeAbsNorm.lean#L29-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/ResCharLeAbsNorm.lean#L29-L34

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

theorem PI.UnitaryGroupMassFormula.CntFormula.resChar_le_absNorm (p : HeightOneSpectrum (𝓞 K)) : resChar p ≤ Ideal.absNorm p.asIdeal := by sorry
