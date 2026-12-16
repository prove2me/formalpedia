-- Prove2me | Theorems.hex_86.hex_16.Thm_GlobalTheory_IopRead_term_reads
-- name    : GlobalTheory.IopRead.term_reads
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T16:10:38.304494+00:00
-- url     : https://prove2.me/theorems/86169983-ff8f-5586-afbc-5fe5f0ff1b79
-- title:
--   Iop Read: term reads
-- statement:
--   The Iop Read construction uses the term reads property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdealIndicatorReadsNormPowMulIntertwinedVacuum.lean#L174-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdealIndicatorReadsNormPowMulIntertwinedVacuum.lean#L174-L260

import Mathlib
import Definitions.hex_d5.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSelfDualCOfSd
import Definitions.hex_83.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealIndicatorReadsNormPowMulIntertwinedVacuum
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical Pointwise
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open Formalism.MainNotions.TaylorLogMetric (VC embT tor0 lamOf Th La Iop Qbar lamC)
open Formalism.MainNotions.StandardLatticesGL3 (TT stdL pt oddE0 Wd La0 Crv inc OhE IntU)
open GlobalTheory.NormSum (Pair intG)
open GlobalTheory.FunObj.SqNum (hatId CongOne skewLat unitBlock cosetVec)
open GlobalTheory.NormExact (Reads Setup IsFinIdl HasFinPart finPt)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (InId IsUnitDet unitChar stdFst)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.StdRead
open scoped TensorProduct nonZeroDivisors
open GlobalTheory.LatVac
open Formalism.L2.DIV (starO starO_coe)
open Formalism.MainNotions.TaylorLogMetric (Hf qH U)
open Formalism.MainNotions.StandardLatticesGL3 (wdPh ee KLat)
open GlobalTheory.SkewIndex (skewEnt)
open GlobalTheory.IndefiniteRowSideFullHecke.PolarLatticePairs (matIn)
open GlobalTheory.ThetaLatticePoints (ptHom)
noncomputable section
open GlobalTheory GlobalTheory.IopRead
variable {D : D7}
variable {S T : HSp D} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {δ : ℂ}
set_option maxHeartbeats 1600000

theorem GlobalTheory.IopRead.term_reads (hc : D.host.ccK = ⊤) (hs : Setup ψ θ S T ⊤ δ 1) {v : WO S T → ℂ}
    (hv : IsLatVac (heisO ψ S T) (latO S T (stdL D S.rank : Set (Fin S.rank → D.host.E))
      (stdL D T.rank : Set (Fin T.rank → D.host.E)) fun _ => True) v)
    {G : VC D S.rank T.rank → ℂ} (hG : G ∈ Th D (tor0 D ⊤ δ) (stdL D S.rank) (stdL D T.rank))
    (hr : Reads ψ θ rfl rfl ⊤ δ 1 G v) {e : AE D} {𝔪 : Ideal (𝓞 D.host.E)} (h : GoodMod e 𝔪)
    {z : Matrix (Fin T.rank) (Fin S.rank) D.host.E} (hz : z ∈ skewMat D 𝔪 S.rank T.rank) :
    Reads ψ θ rfl rfl ⊤ δ 1 (Wd D (tor0 D ⊤ δ) (pt D (tor0 D ⊤ δ) δ z) G) (heisO ψ S T (cA D e • finTens 1 (-z)) v) := by sorry
