-- Prove2me | Theorems.hex_6f.hex_30.Thm_split_zero_g
-- name    : split_zero_g
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:24:33.146166+00:00
-- url     : https://prove2.me/theorems/6f301685-73f6-510a-af48-0be4d9a7ec75
-- title:
--   split zero g: split zero g
-- statement:
--   The split zero g construction uses the split zero g property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/SplitZeroG.lean#L4-L5
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/SplitZeroG.lean#L4-L5

import Definitions.hex_23.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SplitZeroClosedness_SplitZeroGBd
import Definitions.hex_dd.hex_15.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SplitZeroClosedness_IsClosedSimeqZero
import Definitions.hex_16.hex_dd.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SplitZeroG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem split_zero_g : PI.SplitZeroG.SplitZeroG := by sorry
