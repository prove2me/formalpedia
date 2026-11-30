-- Prove2me | Theorems.hex_8f.hex_55.Thm_PI_AutLzFinite_SlopeTestRemainingChoices_autLzFin_main
-- name    : PI.AutLzFinite.SlopeTestRemainingChoices.autLzFin_main
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:41:50.549237+00:00
-- url     : https://prove2.me/theorems/8f55ef53-c8a3-5d4b-b6e6-faa380092e50
-- title:
--   Slope Test Remaining Choices: aut Lz Fin main
-- statement:
--   The Slope Test Remaining Choices construction uses the aut Lz Fin main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeAutomorphismFiniteness/AutLzFinMain.lean#L13-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeAutomorphismFiniteness/AutLzFinMain.lean#L13-L78

import Mathlib
import Definitions.hex_46.hex_94.Def_Formalism_PeriodIntegrals_AutLzFinite
import Definitions.hex_de.hex_69.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeAutomorphismFiniteness_IndSetFinite
import Definitions.hex_30.hex_89.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeAutomorphismFiniteness_AutLzFinMain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AutLzFinite PI.AutLzFinite.SlopeTestRemainingChoices
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem PI.AutLzFinite.SlopeTestRemainingChoices.autLzFin_main (D : D7) : PI.AutLzFinite.AutLzFin D := by sorry
