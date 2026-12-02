-- Prove2me | Theorems.hex_c2.hex_c8.Thm_Formalism_L2_Rows_EMtTied_isoWith_tw
-- name    : Formalism.L2.Rows.EMtTied.isoWith_tw
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T12:06:56.523202+00:00
-- url     : https://prove2.me/theorems/c2c8e004-6656-5156-9476-b8b2409a1265
-- title:
--   EMt Tied: iso With tw
-- statement:
--   The EMt Tied construction uses the iso With tw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HilbertRowConditions/TiedEMt.lean#L38-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HilbertRowConditions/TiedEMt.lean#L38-L42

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

theorem Formalism.L2.Rows.EMtTied.isoWith_tw {D : D7} {C : Formalism.L2.Forms.ColsTiedSym D} {cf : Formalism.L2.Host.CharFrame D} {nch : NChoice D}
    {tp : Formalism.L2.Host.TupTied D cf nch} {Tw : TwForms D} {tw : Formalism.L2.Forms.SymmetricTwistedColumnsAtPrimes tp C Tw} (h : EMtTied D C tw)
    (u : D.what₂.Word) (μ : D.what₂.Tup) (hμ : μ ≠ D.what₂.mu0) :
    IsoWith (D.eMtTw u μ).toLinearMap (fun F G => (Tw.fm u μ).ipP (tw.ptE.jM u μ G) (tw.ptE.jM u μ F)) := by sorry
