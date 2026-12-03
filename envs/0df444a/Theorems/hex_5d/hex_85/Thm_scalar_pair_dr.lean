-- Prove2me | Theorems.hex_5d.hex_85.Thm_scalar_pair_dr
-- name    : scalar_pair_dr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:25:01.212135+00:00
-- url     : https://prove2.me/theorems/5d85fb4e-6b8e-5af5-9f77-1354e848b154
-- title:
--   scalar pair dr: scalar pair dr
-- statement:
--   The scalar pair dr construction uses the scalar pair dr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/ScalarPairDr.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/ScalarPairDr.lean#L5-L6

import Mathlib
import Definitions.hex_cf.hex_c4.Def_Formalism_PeriodIntegrals_ScalarPairDr
import Definitions.hex_b8.hex_1a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarPairOrthogonal_ExistsNeZeroMem
import Definitions.hex_4a.hex_ab.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ScalarPairDr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem scalar_pair_dr (D : Formalism.BasicNotions.D7) (u u' : D.what₂.Word) : PI.ScalarPairDr.ScalarDr D u u' := by sorry
