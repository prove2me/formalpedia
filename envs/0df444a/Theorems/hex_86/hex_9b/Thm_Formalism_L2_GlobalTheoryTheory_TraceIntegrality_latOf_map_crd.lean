-- Prove2me | Theorems.hex_86.hex_9b.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_latOf_map_crd
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.latOf_map_crd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:16:38.580905+00:00
-- url     : https://prove2.me/theorems/869be83b-ff18-5f4d-b141-0285d2f4e017
-- title:
--   Trace Integrality: lat Of map crd
-- statement:
--   The Trace Integrality construction uses the lat Of map crd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/ClassMapArchimedean.lean#L49-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/ClassMapArchimedean.lean#L49-L57

import Definitions.hex_f4.hex_cb.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PacketOfFrameDegree
import Definitions.hex_27.hex_e9.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PTenFrames
import Definitions.hex_92.hex_93.Def_Formalism_LocalToGlobal_Columns_BrpStarLatLattice
import Definitions.hex_db.hex_c0.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ClassMapArchimedean
import Theorems.hex_7b.hex_e8.Thm_Formalism_L2_Geo_Def_G1_IsFrame_map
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
open Module NumberField IsDedekindDomain MvPolynomial
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.HN Formalism.MainNotions.flipTwoThree Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.L2.Col Formalism.BasicNotions.SkeletonIndexLemmas
open Formalism.LFunctionChainParameters.slopeLatticeData (FinPl)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {u : D.what₂.Word} (CV : ColVal D u)

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.latOf_map_crd (c : (D.mem u).C.cls 0) (τ : D.what₂.Tau) (B : Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) D.what₂.LL) :
    (latOf (K := D.what₂.LL) fun a : Fin (D.R.N 0) => ∑ i, B i a • (CV.Q c τ).b ((CV.eQ c τ).symm i)).map
        ((crdQ CV c τ : (CV.Q c τ).V →ₗ[D.what₂.LL] (Fin (D.R.N 0) → D.what₂.LL)).restrictScalars (𝓞 D.what₂.LL)) =
      latOf (K := D.what₂.LL) (famOf (Pi.basisFun D.what₂.LL (Fin (D.R.N 0))) B) := by sorry
