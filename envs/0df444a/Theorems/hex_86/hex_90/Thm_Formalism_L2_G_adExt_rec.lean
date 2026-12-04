-- Prove2me | Theorems.hex_86.hex_90.Thm_Formalism_L2_G_adExt_rec
-- name    : Formalism.L2.G.adExt_rec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:14:58.16365+00:00
-- url     : https://prove2.me/theorems/8690e557-a60a-51b7-b223-eab69fa090e3
-- title:
--   G: ad Ext rec
-- statement:
--   The G construction uses the ad Ext rec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/TiedFamilies/ChiMemSubfield.lean#L35-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/TiedFamilies/ChiMemSubfield.lean#L35-L40

import Definitions.hex_53.hex_10.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePtRec
import Definitions.hex_ca.hex_9e.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_CmpHyp0P
import Definitions.hex_cd.hex_a9.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_NatActRVtupR
import Definitions.hex_84.hex_3a.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_ChiMemSubfield
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.L2.G.Cmp Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.L2.G.adExt_rec (T : ∀ u : D.what₂.Word, Forms0 D u) (u : D.what₂.Word) :
    AdExt ((T u).cls0).lev (embT D) D.what₂.embLL (embFr T u) ((T u).cls0).y := by sorry
