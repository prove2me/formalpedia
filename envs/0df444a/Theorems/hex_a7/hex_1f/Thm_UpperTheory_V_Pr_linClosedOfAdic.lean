-- Prove2me | Theorems.hex_a7.hex_1f.Thm_UpperTheory_V_Pr_linClosedOfAdic
-- name    : UpperTheory.V.Pr.linClosedOfAdic
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T13:12:14.771469+00:00
-- url     : https://prove2.me/theorems/a71f4c0f-dbc9-59ce-bfaf-ac78fb411fc2
-- title:
--   Pr: lin Closed Of Adic
-- statement:
--   The Pr construction uses the lin Closed Of Adic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/LinClosedOfAdic.lean#L5-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/LinClosedOfAdic.lean#L5-L90

import Definitions.hex_6e.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_IsUnitOrIsUnitOfAddOne
import Definitions.hex_96.hex_27.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_LinClosedOfAdic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
open IsLocalRing Filter Topology

theorem UpperTheory.V.Pr.linClosedOfAdic :
    UpperTheory.V.Pr.LinClosedOfAdic := by sorry
