-- Prove2me | Theorems.hex_97.hex_ad.Thm_Formalism_L2_G_Model_testSide
-- name    : Formalism.L2.G.Model.testSide
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T17:02:16.682067+00:00
-- url     : https://prove2.me/theorems/97ad4dcd-4416-4a0c-9a64-e5d9fcb28c19
-- title:
--   Model: test Side
-- statement:
--   The Model construction uses the test Side property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/TestSideFinal.lean#L8-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/TestSideFinal.lean#L8-L8

import Definitions.hex_60.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TestSide
import Definitions.hex_75.hex_d4.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TransposeWords_FormCoreSK
import Definitions.hex_01.hex_61.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TestSideFinal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model

theorem Formalism.L2.G.Model.testSide : Formalism.MainNotions.G.TestSide := by sorry
