-- Prove2me | Theorems.hex_6e.hex_28.Thm_Formalism_L2_Forms_brExists_of_tied
-- name    : Formalism.L2.Forms.brExists_of_tied
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T13:48:43.196689+00:00
-- url     : https://prove2.me/theorems/6e284dfe-7612-5d1e-aba2-78187ed41718
-- title:
--   Forms: br Exists of tied
-- statement:
--   The Forms construction uses the br Exists of tied property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/TiedBrRow.lean#L59-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/TiedBrRow.lean#L59-L63

import Definitions.hex_ec.hex_ab.Def_Formalism_LocalToGlobal_HermitianForms_TiedBrCo
import Definitions.hex_76.hex_d9.Def_Formalism_LocalToGlobal_HermitianForms_TiedBrRep
import Definitions.hex_f7.hex_e4.Def_Formalism_LocalToGlobal_HermitianForms_TiedBrRow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Forms
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts
variable {D : D7} {u : D.what₂.Word}

theorem Formalism.L2.Forms.brExists_of_tied (Tf : FormsTied D u) (hL : LowerLevelCompatible Tf)
    (B : D.what₂.places.Pl → (D.fm u).clsP → Matrix (Fin (D.R.N D.R.m - 1)) (Fin (D.R.N D.R.m - 1)) D.host.E)
    (gP : D.what₂.places.Pl → (D.fm u).clsP → D.what₂.Tau → GL (Fin (D.R.N D.R.m - 1)) ℂ) (h : PendClauses Tf B gP) :
    ∃ P : Pend D u, ArchimedeanSignatureMatching P := by sorry
