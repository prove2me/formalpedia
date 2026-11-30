-- Prove2me | Theorems.hex_84.hex_77.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_idealPow_sgZ
-- name    : Formalism.L2.GlobalTheoryTheory.FamRec.idealPow_sgZ
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T17:19:35.569053+00:00
-- url     : https://prove2.me/theorems/8477ac63-c2e3-5370-a4b5-fd6e77ab3067
-- title:
--   Fam Rec: ideal Pow sg Z
-- statement:
--   The Fam Rec construction uses the ideal Pow sg Z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L406-L423
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L406-L423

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

theorem Formalism.L2.GlobalTheoryTheory.FamRec.idealPow_sgZ {D : D7} (L : SizeData₂ D) (u : D.what₂.Word) :
    slopeLatticeData.idealPow (-(sgZ L u)) = DV.Iu D L u := by sorry
