-- Prove2me | Theorems.hex_55.hex_58.Thm_P2M_PI_SwBig_GU_Supp_mul__a980d4726419
-- name    : P2M_PI_SwBig_GU_Supp_mul__a980d4726419
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:26:04.944392+00:00
-- url     : https://prove2.me/theorems/55589a3b-3028-542d-b809-e3ad89a9ab49
-- title:
--   P2 M PI Sw Big GU Supp mul  a980d4726419: P2 M PI Sw Big GU Supp mul  a980d4726419
-- statement:
--   The P2 M PI Sw Big GU Supp mul  a980d4726419 construction uses the P2 M PI Sw Big GU Supp mul  a980d4726419 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GaussianUniqueness/MulMApply.lean#L124-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GaussianUniqueness/MulMApply.lean#L124-L129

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

theorem P2M_PI_SwBig_GU_Supp_mul__a980d4726419 {A B : Mat k r} {R S T : ℕ → ℕ → Prop} (hA : Supp A R) (hB : Supp B S)
    (hT : ∀ a b c, R a b → S b c → T a c) : Supp (A * B) T := by sorry

alias «PI».«SwBig».«GU».«Supp».«mul'» := P2M_PI_SwBig_GU_Supp_mul__a980d4726419
