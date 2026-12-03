-- Prove2me | Theorems.hex_a4.hex_4d.Thm_PI_ScalarPairDr_W_scalarDr
-- name    : PI.ScalarPairDr.W.scalarDr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:49:34.589186+00:00
-- url     : https://prove2.me/theorems/a44d5e3e-03e4-521f-8c19-26e68fc1ac26
-- title:
--   W: scalar Dr
-- statement:
--   The W construction uses the scalar Dr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ScalarPairOrthogonal/ExistsNeZeroMem.lean#L50-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ScalarPairOrthogonal/ExistsNeZeroMem.lean#L50-L63

import Mathlib
import Definitions.hex_ef.hex_b9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarPairOrthogonal_MemThPairs
import Definitions.hex_33.hex_a8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Skeleton
import Definitions.hex_b8.hex_1a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarPairOrthogonal_ExistsNeZeroMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.ScalarPairDr PI.ScalarPairDr.W
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem PI.ScalarPairDr.W.scalarDr (D : D7) (u u' : D.what₂.Word) : PI.ScalarPairDr.ScalarDr D u u' := by sorry
