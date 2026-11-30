-- Prove2me | Theorems.hex_cd.hex_48.Thm_PI_SwBig_GU_sn_ne_zero
-- name    : PI.SwBig.GU.sn_ne_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:26:52.366959+00:00
-- url     : https://prove2.me/theorems/cd481752-9546-5c84-b810-8a7a086f9ffe
-- title:
--   GU: sn ne zero
-- statement:
--   The GU construction uses the sn ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GaussianUniqueness/MulMApply.lean#L46-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GaussianUniqueness/MulMApply.lean#L46-L47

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

theorem PI.SwBig.GU.sn_ne_zero (i : Fin (2 * r + k + 1)) : sn k r i ≠ 0 := by sorry
