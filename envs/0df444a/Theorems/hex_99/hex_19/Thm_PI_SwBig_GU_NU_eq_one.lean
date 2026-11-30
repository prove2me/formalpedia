-- Prove2me | Theorems.hex_99.hex_19.Thm_PI_SwBig_GU_NU_eq_one
-- name    : PI.SwBig.GU.NU_eq_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:30:05.661356+00:00
-- url     : https://prove2.me/theorems/99191069-d703-59bd-8d8b-71eb71e0e107
-- title:
--   GU: NU eq one
-- statement:
--   The GU construction uses the NU eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GaussianUniqueness/MulMApply.lean#L173-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GaussianUniqueness/MulMApply.lean#L173-L180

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

theorem PI.SwBig.GU.NU_eq_one {A : Mat k r} (h : NU A) (hs : Supp A (fun a b => b ≤ a)) : A = 1 := by sorry
