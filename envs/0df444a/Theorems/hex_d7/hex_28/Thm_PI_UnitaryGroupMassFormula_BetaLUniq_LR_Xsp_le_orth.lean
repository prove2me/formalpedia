-- Prove2me | Theorems.hex_d7.hex_28.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_LR_Xsp_le_orth
-- name    : PI.UnitaryGroupMassFormula.BetaLUniq.LR.Xsp_le_orth
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T04:41:44.558569+00:00
-- url     : https://prove2.me/theorems/d7280e5c-d63f-5371-92ae-5f635f740541
-- title:
--   LR: Xsp le orth
-- statement:
--   The LR construction uses the Xsp le orth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaUniqueness/LineReduce.lean#L60-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaUniqueness/LineReduce.lean#L60-L66

import Mathlib
import Definitions.hex_33.hex_a8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Skeleton
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_ad.hex_10.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_LineReduce
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaLUniq
open PI.UnitaryGroupMassFormula.BetaLUniq.LR
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}

theorem PI.UnitaryGroupMassFormula.BetaLUniq.LR.Xsp_le_orth {r : ℕ} {T : E} (F : LFlag S r T) : Xsp F ≤ orth S (Xsp F) := by sorry
