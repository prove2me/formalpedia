-- Prove2me | Theorems.hex_98.hex_53.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_tau_atT
-- name    : Formalism.L2.GlobalTheoryTheory.FamRec.tau_atT
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T17:19:49.432658+00:00
-- url     : https://prove2.me/theorems/9853fcfd-f0d0-5c76-a508-2ca3f482cf0a
-- title:
--   Fam Rec: tau at T
-- statement:
--   The Fam Rec construction uses the tau at T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L884-L888
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L884-L888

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
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
variable {D : D7} (L : SizeData₂ D) (m : ℕ) (A : Mx D)

theorem Formalism.L2.GlobalTheoryTheory.FamRec.tau_atT (htT : ∀ u w, D.what₂.places.resChar w = (D.mem u).A.T → L.tau w = 0) (u : D.what₂.Word)
    {z : slopeLatticeData.FinPl D.what₂.LL} (hz : LChain2.prBelow z = (D.mem u).A.T) : tauZ L z = 0 := by sorry
