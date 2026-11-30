-- Prove2me | Theorems.hex_4f.hex_4d.Thm_PI_SwBig_GU_NU_inv
-- name    : PI.SwBig.GU.NU.inv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:29:57.7882+00:00
-- url     : https://prove2.me/theorems/4f4d7144-ef0a-5826-b0f4-317fe893d1ed
-- title:
--   NU: inv
-- statement:
--   The NU construction uses the inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GaussianUniqueness/MulMApply.lean#L155-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GaussianUniqueness/MulMApply.lean#L155-L164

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

theorem PI.SwBig.GU.NU.inv {g : Mat k r} (hg : g ∈ UH (Hpk k r)) (hN : NU g) : NU g⁻¹ := by sorry
