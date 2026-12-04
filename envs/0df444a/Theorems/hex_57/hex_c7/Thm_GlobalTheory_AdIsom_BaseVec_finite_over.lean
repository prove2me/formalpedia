-- Prove2me | Theorems.hex_57.hex_c7.Thm_GlobalTheory_AdIsom_BaseVec_finite_over
-- name    : GlobalTheory.AdIsom.BaseVec.finite_over
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:56:56.087483+00:00
-- url     : https://prove2.me/theorems/57c7ffeb-7e31-5a10-90b4-bd9a9d327b90
-- title:
--   Base Vec: finite over
-- statement:
--   The Base Vec construction uses the finite over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsIsAdelicGlueVectorOfGlueBaseData.lean#L85-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsIsAdelicGlueVectorOfGlueBaseData.lean#L85-L96

import Mathlib
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_19.hex_44.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsAdelicGlueVectorOfGlueBaseData
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Matrix
open Formalism.L2.DIV (Pl)
open Formalism.IndefR.Lev (EAf)
open Formalism.IndefR.Datum (IsSelfDualC)
open GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents GlobalTheory.AdIsom
open GlobalTheory.StdFrames hiding OA
open GlobalTheory.IdemSupport (cP)
open GlobalTheory GlobalTheory.AdIsom GlobalTheory.AdIsom.BaseVec
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.AdIsom.BaseVec.finite_over (u : D.what₂.Word) :
    {Q : Pl D.host.E | (((D.mem u).A.T : ℕ) : 𝓞 D.host.E) ∈ Q.asIdeal}.Finite := by sorry
