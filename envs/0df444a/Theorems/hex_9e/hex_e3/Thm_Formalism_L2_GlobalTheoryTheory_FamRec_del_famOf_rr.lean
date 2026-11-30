-- Prove2me | Theorems.hex_9e.hex_e3.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_del_famOf_rr
-- name    : Formalism.L2.GlobalTheoryTheory.FamRec.del_famOf_rr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:14:57.009687+00:00
-- url     : https://prove2.me/theorems/9ee39691-43ff-5134-93b8-970596a4a2de
-- title:
--   Fam Rec: del fam Of rr
-- statement:
--   The Fam Rec construction uses the del fam Of rr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L442-L449
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L442-L449

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters

theorem Formalism.L2.GlobalTheoryTheory.FamRec.del_famOf_rr {D : D7} (L : SizeData₂ D) (m : ℕ) (A : Mx D) (h : 0 < D.what₂.Dall) :
    (famOf L m A).del = D.what₂.delp := by sorry
