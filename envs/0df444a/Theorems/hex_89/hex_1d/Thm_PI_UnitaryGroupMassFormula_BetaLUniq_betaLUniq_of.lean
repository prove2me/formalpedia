-- Prove2me | Theorems.hex_89.hex_1d.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_betaLUniq_of
-- name    : PI.UnitaryGroupMassFormula.BetaLUniq.betaLUniq_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:24:17.606305+00:00
-- url     : https://prove2.me/theorems/891d8404-9e33-43d7-ad26-c5ec3a06fc28
-- title:
--   Beta LUniq: beta LUniq of
-- statement:
--   The Beta LUniq construction uses the beta LUniq of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaUniqueness/Skeleton.lean#L71-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaUniqueness/Skeleton.lean#L71-L79

import Mathlib
import Definitions.hex_49.hex_58.Def_Formalism_PeriodIntegrals_BetaLUniq
import Definitions.hex_33.hex_a8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Skeleton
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
open PI.BetaLUniq
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem PI.UnitaryGroupMassFormula.BetaLUniq.betaLUniq_of (h1 : GramNondeg) (h2 : AgreeOnH) (h3 : WAniso) (h4 : LineReduce)
    (h5 : EigenvalueLastLineOne) : PI.BetaLUniq := by sorry
