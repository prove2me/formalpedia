-- Prove2me | Theorems.hex_9a.hex_db.Thm_Formalism_L2_Rows_EMtTied_isometry_at_base_tuple
-- name    : Formalism.L2.Rows.EMtTied.isometry_at_base_tuple
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T12:06:56.568045+00:00
-- url     : https://prove2.me/theorems/9adb3d8e-d2a5-53a1-90eb-4c1bcf630b0a
-- title:
--   EMt Tied: isometry at base tuple
-- statement:
--   The EMt Tied construction uses the isometry at base tuple property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HilbertRowConditions/TiedEMt.lean#L44-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HilbertRowConditions/TiedEMt.lean#L44-L48

import Definitions.hex_2f.hex_5b.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwSymAll
import Definitions.hex_97.hex_b8.Def_Formalism_LocalToGlobal_HilbertRowConditions_TiedEMt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions
open Formalism Formalism.L2 Formalism.L2.Rows

theorem Formalism.L2.Rows.EMtTied.isometry_at_base_tuple {D : D7} {C : Formalism.L2.Forms.ColsTiedSym D} {cf : Formalism.L2.Host.CharFrame D} {nch : NChoice D}
    {tp : Formalism.L2.Host.TupTied D cf nch} {Tw : TwForms D} {tw : Formalism.L2.Forms.SymmetricTwistedColumnsAtPrimes tp C Tw} (h : EMtTied D C tw)
    (u : D.what₂.Word) :
    IsoWith (D.eMt u).toLinearMap (fun F G => (D.fm u).ipP ((C.forms u).jM G) ((C.forms u).jM F)) := by sorry
