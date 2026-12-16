-- Prove2me | Theorems.hex_d6.hex_20.Thm_Formalism_L2_G_gTiedAll_of_isRecC
-- name    : Formalism.L2.G.gTiedAll_of_isRecC
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-14T06:06:46.007981+00:00
-- url     : https://prove2.me/theorems/d620af1a-fe1a-566a-bd80-33a395dac999
-- title:
--   G: g Tied All of is Rec C
-- statement:
--   The G construction uses the g Tied All of is Rec C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/TiedFamilies/GTiedFOfIsRecCEv.lean#L53-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/TiedFamilies/GTiedFOfIsRecCEv.lean#L53-L56

import Definitions.hex_c1.hex_39.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_FullTiedCBase
import Definitions.hex_4f.hex_ec.Def_Formalism_LocalToGlobal_GroupLattices_LinkGConcreteNoKer
import Definitions.hex_26.hex_05.Def_Formalism_SharpRestriction_SmoothDesignExistence_DGamSmooth
import Definitions.hex_c0.hex_2e.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_IntSplitOf
import Definitions.hex_13.hex_16.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_RecThm
import Definitions.hex_c6.hex_23.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TieIwLevTieOf
import Definitions.hex_ca.hex_9e.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_CmpHyp0P
import Definitions.hex_ac.hex_2b.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_SelfDualAtColLevel
import Definitions.hex_9e.hex_81.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_GTiedFOfIsRecCEv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G NumberField IsDedekindDomain Formalism.UG Formalism.L2.Forms
open Formalism Formalism.L2 Formalism.L2.G
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.BasicNotions.factResChar

theorem Formalism.L2.G.gTiedAll_of_isRecC {D : D7} {Gt : GatTies D} {c : LatCmp D} (h : IsRecC D Gt c) : Nonempty (GroupCompatibilityAll D Gt c) := by sorry
