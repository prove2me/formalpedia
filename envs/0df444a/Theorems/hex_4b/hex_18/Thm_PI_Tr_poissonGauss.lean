-- Prove2me | Theorems.hex_4b.hex_18.Thm_PI_Tr_poissonGauss
-- name    : PI.Tr.poissonGauss
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T06:57:56.787778+00:00
-- url     : https://prove2.me/theorems/4b189c27-9db2-4c4a-86fb-1004a32c10f3
-- title:
--   Tr: poisson Gauss
-- statement:
--   The Tr construction uses the poisson Gauss property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeTransference/Poisson.lean#L406-L506
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeTransference/Poisson.lean#L406-L506

import Mathlib
import Definitions.hex_e5.hex_49.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeTransference_InstIsZLatticeDualLat
import Definitions.hex_93.hex_1b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeTransference_Poisson
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
open scoped Real
noncomputable section
open PI PI.Tr

theorem PI.Tr.poissonGauss : PoissonGauss := by sorry
