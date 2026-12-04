-- Prove2me | Theorems.hex_8a.hex_32.Thm_PI_UnitaryGroupMassFormula_UJClassMass_tensor_localization
-- name    : PI.UnitaryGroupMassFormula.UJClassMass.tensor_localization
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T05:50:11.320075+00:00
-- url     : https://prove2.me/theorems/8a32fa95-8acb-5542-94fa-ae99712b8d84
-- title:
--   UJClass Mass: tensor localization
-- statement:
--   The UJClass Mass construction uses the tensor localization property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/UnitaryClassMass/UnitaryClassMass.lean#L13-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/UnitaryClassMass/UnitaryClassMass.lean#L13-L13

import Definitions.hex_03.hex_8e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassMass_UJClassMassOfHerm
import Definitions.hex_b3.hex_3f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassMass_PHermCL
import Definitions.hex_2a.hex_7f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassMass_PHermXB
import Definitions.hex_7c.hex_86.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassMass_LocalIntegralOfSubstitution
import Definitions.hex_08.hex_9d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassMass_TcoordBound
import Definitions.hex_d7.hex_9c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassMass_PHermC
import Definitions.hex_0d.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassMass_LatticesCloseLocally
import Definitions.hex_18.hex_40.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassMass_UnitaryClassMass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.UJClassMass

theorem PI.UnitaryGroupMassFormula.UJClassMass.tensor_localization : TensLoc := by sorry
