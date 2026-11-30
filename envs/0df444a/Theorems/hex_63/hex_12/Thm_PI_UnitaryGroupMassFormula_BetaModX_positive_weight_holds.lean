-- Prove2me | Theorems.hex_63.hex_12.Thm_PI_UnitaryGroupMassFormula_BetaModX_positive_weight_holds
-- name    : PI.UnitaryGroupMassFormula.BetaModX.positive_weight_holds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:28:16.650682+00:00
-- url     : https://prove2.me/theorems/6312eb67-9f30-5ce1-8a8d-deb595a3aa98
-- title:
--   Beta Mod X: positive weight holds
-- statement:
--   The Beta Mod X construction uses the positive weight holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaModuloX/PositiveWeightHolds.lean#L17-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaModuloX/PositiveWeightHolds.lean#L17-L105

import Mathlib
import Definitions.hex_22.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaModuloX_Skeleton
import Definitions.hex_fc.hex_b2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_WAniso
import Definitions.hex_c1.hex_6d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaModuloX_PositiveWeightHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaModX
open PI.UnitaryGroupMassFormula.BetaLUniq
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem PI.UnitaryGroupMassFormula.BetaModX.positive_weight_holds : PosW := by sorry
