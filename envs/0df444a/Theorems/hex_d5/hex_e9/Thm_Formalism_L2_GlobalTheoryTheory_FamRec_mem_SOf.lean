-- Prove2me | Theorems.hex_d5.hex_e9.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_mem_SOf
-- name    : Formalism.L2.GlobalTheoryTheory.FamRec.mem_SOf
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:41:10.244715+00:00
-- url     : https://prove2.me/theorems/d5e9383c-e654-53a0-bceb-3de6b9913d0e
-- title:
--   Fam Rec: mem SOf
-- statement:
--   The Fam Rec construction uses the mem SOf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L55-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L55-L63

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
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
variable {D : D7} (L : SizeData₂ D)

theorem Formalism.L2.GlobalTheoryTheory.FamRec.mem_SOf (z : slopeLatticeData.FinPl D.what₂.LL) : z ∈ SOf L ↔ LChain2.prBelow z ∈ prOf L := by sorry
