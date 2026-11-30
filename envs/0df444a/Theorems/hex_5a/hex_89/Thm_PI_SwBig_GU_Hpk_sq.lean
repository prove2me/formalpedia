-- Prove2me | Theorems.hex_5a.hex_89.Thm_PI_SwBig_GU_Hpk_sq
-- name    : PI.SwBig.GU.Hpk_sq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:48:46.044586+00:00
-- url     : https://prove2.me/theorems/5a89c491-a5f5-5b28-8172-302634619a47
-- title:
--   GU: Hpk sq
-- statement:
--   The GU construction uses the Hpk sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GaussianUniqueness/MulMApply.lean#L88-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GaussianUniqueness/MulMApply.lean#L88-L89

import Mathlib
import Definitions.hex_fc.hex_3c.Def_Formalism_PeriodIntegrals_LongWeylElementSquare
import Definitions.hex_cd.hex_e9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GaussianUniqueness_MulMApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PI PI.SwBig PI.SwBig.GU
variable {k r : ℕ}

theorem PI.SwBig.GU.Hpk_sq : Hpk k r * Hpk k r = 1 := by sorry
