-- Prove2me | Theorems.hex_7b.hex_a7.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_card_RR
-- name    : Formalism.L2.GlobalTheoryTheory.FamRec.card_RR
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:42:28.818272+00:00
-- url     : https://prove2.me/theorems/7ba7893e-0cce-57b4-bff3-c1ed01e5181c
-- title:
--   Fam Rec: card RR
-- statement:
--   The Fam Rec construction uses the card RR property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L433-L434
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L433-L434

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

theorem Formalism.L2.GlobalTheoryTheory.FamRec.card_RR (D : D7) : Fintype.card D.div.RR.ι = D.what₂.Drows := by sorry
