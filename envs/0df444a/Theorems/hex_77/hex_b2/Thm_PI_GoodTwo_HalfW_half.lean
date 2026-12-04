-- Prove2me | Theorems.hex_77.hex_b2.Thm_PI_GoodTwo_HalfW_half
-- name    : PI.GoodTwo.HalfW.half
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T22:59:11.222489+00:00
-- url     : https://prove2.me/theorems/77b288d1-4b7d-5177-a673-c19b7673ab03
-- title:
--   Half W: half
-- statement:
--   The Half W construction uses the half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DyadicStableLattices/HalfMain.lean#L97-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DyadicStableLattices/HalfMain.lean#L97-L132

import Definitions.hex_71.hex_f3.Def_Formalism_PeriodIntegrals_GoodTwo
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_78.hex_7e.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_Deuring
import Definitions.hex_59.hex_e4.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJInt
import Definitions.hex_0d.hex_c8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_HalfMain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.GoodTwo PI.GoodTwo.HalfW
open Formalism.L2.Th1.CM (HasCMBy omegaK jInv)
open Formalism.L2.Th1.F (scalePair)

theorem PI.GoodTwo.HalfW.half : Half := by sorry
