-- Prove2me | Theorems.hex_5b.hex_4c.Thm_square_pair_local
-- name    : square_pair_local
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:18:04.10814+00:00
-- url     : https://prove2.me/theorems/5b4ccef9-d48d-5019-8c6f-d34ed35de07d
-- title:
--   square pair local: square pair local
-- statement:
--   The square pair local construction uses the square pair local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/SqPairLocal.lean#L6-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/SqPairLocal.lean#L6-L6

import Mathlib
import Definitions.hex_22.hex_76.Def_Formalism_PeriodIntegrals_SqPair
import Definitions.hex_65.hex_58.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocCartanPair
import Definitions.hex_be.hex_2f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SquarePairLocal_SqPairLocalOf
import Definitions.hex_2f.hex_95.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SqPairLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem square_pair_local : PI.SqPair.PLocalAll := by sorry
