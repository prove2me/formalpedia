-- Prove2me | Theorems.hex_51.hex_ca.Thm_Formalism_L2_PairingIndexBounds_Rec_model_at_split_places_holds
-- name    : Formalism.L2.PairingIndexBounds.Rec.model_at_split_places_holds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:46:51.117516+00:00
-- url     : https://prove2.me/theorems/51cab832-0245-56ef-bf07-89bb15117766
-- title:
--   Rec: model at split places holds
-- statement:
--   The Rec construction uses the model at split places holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/HalvesRecursion/Outright.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/HalvesRecursion/Outright.lean#L8-L9

import Definitions.hex_f8.hex_82.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_ModelXiOfParts
import Definitions.hex_26.hex_ed.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_MovesComposeOfParts
import Definitions.hex_23.hex_a4.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PThIndep
import Definitions.hex_8b.hex_a2.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PSelfDual
import Definitions.hex_9e.hex_c3.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_Outright
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Rec

theorem Formalism.L2.PairingIndexBounds.Rec.model_at_split_places_holds (D : Formalism.BasicNotions.D7) : Formalism.MainNotions.GL3Theta.modelXi D := by sorry
