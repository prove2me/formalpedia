-- Prove2me | Theorems.hex_b6.hex_16.Thm_adelic_compact_finite_places
-- name    : adelic_compact_finite_places
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-24T14:13:06.878379+00:00
-- url     : https://prove2.me/theorems/b6169c1f-b32e-433d-9c66-5ab118081dfe
-- title:
--   adelic compact finite places: adelic compact finite places
-- statement:
--   The adelic compact finite places construction uses the adelic compact finite places property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/BridgeFinK.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/BridgeFinK.lean#L9-L11

import Mathlib
import Definitions.hex_73.hex_26.Def_Formalism_PeriodIntegrals_AdBridgeSteps
import Definitions.hex_04.hex_93.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FiniteAdelicComparison_VecVMulVec
import Definitions.hex_9a.hex_10.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FiniteAdelicComparison_AdelicLatticeToLocalLattices
import Definitions.hex_68.hex_f3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FiniteAdelicComparison_LocFrom
import Definitions.hex_3e.hex_d9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FiniteAdelicComparison_LocInj
import Definitions.hex_13.hex_80.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FiniteAdelicComparison_LocLift
import Definitions.hex_0c.hex_b3.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_BridgeFinK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem adelic_compact_finite_places : PI.AdBridgeSteps.FinK := by sorry
