-- Prove2me | Theorems.hex_d5.hex_d9.Thm_hasse_order_bound
-- name    : hasse_order_bound
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:22:52.214448+00:00
-- url     : https://prove2.me/theorems/d5d95d2e-35eb-526d-9038-06254a0f4180
-- title:
--   hasse order bound: hasse order bound
-- statement:
--   The hasse order bound construction uses the hasse order bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/HasseOrdBd.lean#L7-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/HasseOrdBd.lean#L7-L9

import Definitions.hex_f2.hex_85.Def_Formalism_PeriodIntegrals_HasseOrdBd
import Definitions.hex_52.hex_6c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HasseOrderBound_Development
import Definitions.hex_e0.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HasseOrderBound_CompositionalInverseSymm
import Definitions.hex_4d.hex_a7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HasseOrderBound_OrthogonalSplitPolarizationVanishes
import Definitions.hex_c7.hex_64.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HasseOrderBound_AddPreservesExpCongruence
import Definitions.hex_55.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HasseOrdBd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem hasse_order_bound : PI.HasseOrdBd := by sorry
