-- Prove2me | Theorems.hex_61.hex_c6.Thm_PI_SwBig_GU_bigCell_eq
-- name    : PI.SwBig.GU.bigCell_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:48:46.909862+00:00
-- url     : https://prove2.me/theorems/61c6c7a5-6c07-5637-a59a-8218f15f7f73
-- title:
--   GU: big Cell eq
-- statement:
--   The GU construction uses the big Cell eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GaussianUniqueness/MulMApply.lean#L81-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GaussianUniqueness/MulMApply.lean#L81-L86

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

theorem PI.SwBig.GU.bigCell_eq (c : Fin r → ℂ) : bigCell k r c 1 = M k r (tv k r c) := by sorry
