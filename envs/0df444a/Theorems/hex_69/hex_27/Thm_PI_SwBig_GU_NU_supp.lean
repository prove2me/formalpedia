-- Prove2me | Theorems.hex_69.hex_27.Thm_PI_SwBig_GU_NU_supp
-- name    : PI.SwBig.GU.NU_supp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:30:09.226484+00:00
-- url     : https://prove2.me/theorems/692774f1-51cc-5a18-b6fa-38fa63caa8e2
-- title:
--   GU: NU supp
-- statement:
--   The GU construction uses the NU supp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GaussianUniqueness/MulMApply.lean#L166-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GaussianUniqueness/MulMApply.lean#L166-L171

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

theorem PI.SwBig.GU.NU_supp {A : Mat k r} (h : NU A) : Supp A (fun a b => a ≤ b) := by sorry
