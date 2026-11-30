-- Prove2me | Theorems.hex_90.hex_d6.Thm_PI_ScalarPairDr_W_X_le_spanE_XS
-- name    : PI.ScalarPairDr.W.X_le_spanE_XS
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:25:31.963588+00:00
-- url     : https://prove2.me/theorems/90d654a3-24c0-5af1-876a-acd9b2870adf
-- title:
--   W: X le span E XS
-- statement:
--   The W construction uses the X le span E XS property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ScalarPairOrthogonal/ExistsNeZeroMem.lean#L33-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ScalarPairOrthogonal/ExistsNeZeroMem.lean#L33-L44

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

theorem PI.ScalarPairDr.W.X_le_spanE_XS (D : D7) {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T) :
    F0.X ≤ spanE (VS D) (XS D F0) := by sorry
