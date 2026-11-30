-- Prove2me | Theorems.hex_8a.hex_98.Thm_PI_SwBig_GU_sn_sg
-- name    : PI.SwBig.GU.sn_sg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T05:24:23.70809+00:00
-- url     : https://prove2.me/theorems/8a985abc-a709-5c5b-8b33-f7d8a32e2aaa
-- title:
--   GU: sn sg
-- statement:
--   The GU construction uses the sn sg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GaussianUniqueness/MulMApply.lean#L40-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GaussianUniqueness/MulMApply.lean#L40-L41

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

theorem PI.SwBig.GU.sn_sg (i : Fin (2 * r + k + 1)) : sn k r (sg k r i) = sn k r i := by sorry
