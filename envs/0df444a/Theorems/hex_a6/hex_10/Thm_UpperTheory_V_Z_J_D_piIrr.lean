-- Prove2me | Theorems.hex_a6.hex_10.Thm_UpperTheory_V_Z_J_D_piIrr
-- name    : UpperTheory.V.Z.J.D.piIrr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T14:20:54.577484+00:00
-- url     : https://prove2.me/theorems/a610f248-85c1-58e7-bb14-d0150036f57f
-- title:
--   D: pi Irr
-- statement:
--   The D construction uses the pi Irr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LinkedUnramifiedChains/TeichmullerParts/SubalgebraIntegrality/PiRepTprod.lean#L118-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LinkedUnramifiedChains/TeichmullerParts/SubalgebraIntegrality/PiRepTprod.lean#L118-L127

import Definitions.hex_15.hex_ac.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_TeichmullerParts_UnramifiedTrivialInertialType
import Definitions.hex_1c.hex_46.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IrrIff
import Definitions.hex_ff.hex_9a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_TeichmullerParts_SubalgebraIntegrality_PiRepTprod
import Theorems.hex_31.hex_11.Thm_Formalism_L2_SG_Pf_IdBlocks2_Geo_piIrr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.Z.J.D
open scoped TensorProduct

theorem UpperTheory.V.Z.J.D.piIrr :
    BoxIrr → PiIrr := by sorry
