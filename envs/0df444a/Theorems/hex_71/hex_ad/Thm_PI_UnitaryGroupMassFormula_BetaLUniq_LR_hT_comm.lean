-- Prove2me | Theorems.hex_71.hex_ad.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_LR_hT_comm
-- name    : PI.UnitaryGroupMassFormula.BetaLUniq.LR.hT_comm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T23:07:32.048616+00:00
-- url     : https://prove2.me/theorems/71ad89fd-a934-56c8-ba6e-927e1cf480f2
-- title:
--   LR: h T comm
-- statement:
--   The LR construction uses the h T comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaUniqueness/LineReduce.lean#L29-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaUniqueness/LineReduce.lean#L29-L29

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

theorem PI.UnitaryGroupMassFormula.BetaLUniq.LR.hT_comm {x y : S.V} : S.hT x y = 0 ↔ S.hT y x = 0 := by sorry
