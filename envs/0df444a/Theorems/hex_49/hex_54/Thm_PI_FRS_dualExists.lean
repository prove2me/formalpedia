-- Prove2me | Theorems.hex_49.hex_54.Thm_PI_FRS_dualExists
-- name    : PI.FRS.dualExists
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T04:35:25.090943+00:00
-- url     : https://prove2.me/theorems/4954d51e-f6df-402c-8924-deb783008b49
-- title:
--   FRS: dual Exists
-- statement:
--   The FRS construction uses the dual Exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FlagScalarRelevance/DualExistsAlt.lean#L10-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FlagScalarRelevance/DualExistsAlt.lean#L10-L49

import Mathlib
import Definitions.hex_9c.hex_22.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagScalarRelevance_DualExists
import Definitions.hex_4a.hex_0d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagScalarRelevance_DualExistsAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.FRS
open NumberField Formalism.BasicNotions Formalism.MainNotions.S

theorem PI.FRS.dualExists : DualExists := by sorry
