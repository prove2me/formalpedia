-- Prove2me | Theorems.hex_6b.hex_2a.Thm_PI_sc_mu_exists
-- name    : PI.sc_mu_exists
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T05:47:55.194939+00:00
-- url     : https://prove2.me/theorems/6b2a9a11-4e1e-4bd1-bd91-bfee8808558a
-- title:
--   PI: sc mu exists
-- statement:
--   The PI construction uses the sc mu exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/ScMuExists.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/ScMuExists.lean#L8-L9

import Mathlib
import Definitions.hex_49.hex_a4.Def_Formalism_PeriodIntegrals_ScMuExists
import Definitions.hex_18.hex_6d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MeasureDecomposition_TargetOfInstDecomp
import Definitions.hex_8e.hex_5c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MeasureDecomposition_InstAll
import Definitions.hex_81.hex_d9.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ScMuExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI

theorem PI.sc_mu_exists : PI.ScMuExists.Target := by sorry
