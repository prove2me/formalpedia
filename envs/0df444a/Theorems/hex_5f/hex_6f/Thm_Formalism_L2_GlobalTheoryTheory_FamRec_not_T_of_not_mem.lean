-- Prove2me | Theorems.hex_5f.hex_6f.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_not_T_of_not_mem
-- name    : Formalism.L2.GlobalTheoryTheory.FamRec.not_T_of_not_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T17:19:41.562637+00:00
-- url     : https://prove2.me/theorems/5f6f2d70-c3fb-5773-813f-9aeaa8f3deee
-- title:
--   Fam Rec: not T of not mem
-- statement:
--   The Fam Rec construction uses the not T of not mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L78-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L78-L80

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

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

theorem Formalism.L2.GlobalTheoryTheory.FamRec.not_T_of_not_mem {z : slopeLatticeData.FinPl D.what₂.LL} (hz : z ∉ SOf L) (u : D.what₂.Word) :
    D.what₂.places.resChar (plB D z) ≠ (D.mem u).A.T := by sorry
