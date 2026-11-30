-- Prove2me | Theorems.hex_71.hex_7b.Thm_local_dual_generation
-- name    : local_dual_generation
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T16:32:34.44264+00:00
-- url     : https://prove2.me/theorems/717bd78c-3699-51eb-a594-a2cdcb882b6f
-- title:
--   local dual generation: local dual generation
-- statement:
--   The local dual generation construction uses the local dual generation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/LocDualGen.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/LocDualGen.lean#L6-L7

import Mathlib
import Definitions.hex_0e.hex_74.Def_Formalism_PeriodIntegrals_LocDualGen
import Definitions.hex_df.hex_3e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalDualGenerator_LocDualGenOf
import Definitions.hex_7f.hex_96.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalDualGenerator_UnramifiedDualGenerator
import Definitions.hex_0c.hex_88.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocDualGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem local_dual_generation : PI.LocDualGen.Stmt := by sorry
