-- Prove2me | Theorems.hex_56.hex_d0.Thm_PI_AmpRootCommon_hs_sq
-- name    : PI.AmpRootCommon.hs_sq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:39:34.931904+00:00
-- url     : https://prove2.me/theorems/56d02ee9-899c-5eec-9e40-2982a9d7baf4
-- title:
--   Amp Root Common: hs sq
-- statement:
--   The Amp Root Common construction uses the hs sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RootSubgroupBasics/FlagMatLower.lean#L36-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RootSubgroupBasics/FlagMatLower.lean#L36-L38

import Definitions.hex_2e.hex_ed.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RootMeasBig
import Definitions.hex_48.hex_f9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupBasics_FlagMatLower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open PI PI.AmpRootCommon
open Formalism.QuantumDeterminants Formalism.MainNotions.S
variable {k r : ℕ}

theorem PI.AmpRootCommon.hs_sq (i : ℕ) : hs k r i * hs k r i = 1 := by sorry
