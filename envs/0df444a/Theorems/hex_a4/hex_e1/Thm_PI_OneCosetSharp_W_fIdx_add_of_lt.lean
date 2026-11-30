-- Prove2me | Theorems.hex_a4.hex_e1.Thm_PI_OneCosetSharp_W_fIdx_add_of_lt
-- name    : PI.OneCosetSharp.W.fIdx_add_of_lt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T08:18:28.464282+00:00
-- url     : https://prove2.me/theorems/a4e13423-46d7-4e6a-87db-10cdac5ecbca
-- title:
--   W: f Idx add of lt
-- statement:
--   The W construction uses the f Idx add of lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/projection2/Assemble.lean#L45-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/projection2/Assemble.lean#L45-L48

import Definitions.hex_57.hex_f6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_projection2_KappaZero
import Definitions.hex_ee.hex_f0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_projection2_Assemble
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OneCosetSharp PI.OneCosetSharp.W
open Loc LocE

theorem PI.OneCosetSharp.W.fIdx_add_of_lt (k₀ c n i : ℕ) (hi : i < c) : fIdx k₀ c n (k₀ + i) = n + i := by sorry
