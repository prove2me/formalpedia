-- Prove2me | Theorems.hex_5b.hex_42.Thm_GlobalTheory_TopVal_TwSet_mem_levS_of_reads
-- name    : GlobalTheory.TopVal.TwSet.mem_levS_of_reads
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:03:43.465074+00:00
-- url     : https://prove2.me/theorems/5b4255b5-b3e8-5ab1-aa1c-58407110c4cb
-- title:
--   Tw Set: mem lev S of reads
-- statement:
--   The Tw Set construction uses the mem lev S of reads property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemLevelIffTwistedClass.lean#L91-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemLevelIffTwistedClass.lean#L91-L126

import Mathlib
import Definitions.hex_7b.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PeriodSingle
import Definitions.hex_d7.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MovedReadingSameMapsBaseReadingAgrees
import Definitions.hex_fd.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ColsStdOfBWit
import Definitions.hex_e8.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LevelTrueOfWitness
import Definitions.hex_34.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemCutQGrp
import Definitions.hex_a4.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelReadingRationalAtTwistExtendsIntegralUnitarStatement
import Definitions.hex_a2.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistedTupleReadingLevelCharacterStatement
import Definitions.hex_5b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemLevelIffTwistedClass
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_df.hex_a4.Thm_GlobalTheory_BigTop_PtAt_Realised_sp
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host
import Theorems.hex_af.hex_07.Thm_GlobalTheory_ShFam_LocTie_lat
import Theorems.hex_94.hex_61.Thm_GlobalTheory_ThetaInversion_chi
import Theorems.hex_89.hex_d0.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Transport_cg
import Theorems.hex_de.hex_6a.Thm_ReciprocityTheory_L2DbarEstimates_F_chi
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TopVal GlobalTheory.TopVal.TwSet
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.UG GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TypeLev Matrix Formalism.L2.Forms GlobalTheory.SeeSaw.TwLev
open Formalism.IndefR Formalism.IndefR.Links GlobalTheory.SeeSaw.TopLevel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 2000000

theorem GlobalTheory.TopVal.TwSet.mem_levS_of_reads {B : Base} {X : PreX B.toPre} (I : TC B X) (hOk : I.Ok) (hPins : TC.Pins B X) (l : I.Laws)
    (Z : TC.Later B (I.cols l)) (a : I.ι) {bad : Set (HeightOneSpectrum (𝓞 (I.rec7 l Z).host.F))}
    (S : StepLevel (I.rec7 l Z).host.F (I.rec7 l Z).host.E (sigD (I.rec7 l Z)) (gramP (I.rec7 l Z)) 1 (I.rec7 l Z).R.f bad)
    {y lat st} (hK : I.ReadsP a S.Lb S.U S.chi y lat st)
    (β : GL (Fin (I.rec7 l Z).sp.X'.rank) (Lev.EAf (I.rec7 l Z))) (hβ : β = 1)
    (Pg Q : Finset (Pl (I.rec7 l Z).host.E)) (hPg : Pg = (B.primes X).vGs) (hQ : Q = I.Q a)
    (P' : LevelP Pg B.R.r ℂ) (hH : ∀ g, g ∈ P'.H ↔ ∀ PP (h : PP ∈ (B.primes X).vGs) (h' : PP ∈ Pg), g ⟨PP, h'⟩ ∈ (I.Ps ⟨PP, h⟩).H)
    (cg : ℕ → ∀ PP : Pl (I.rec7 l Z).host.E, (kP PP)ˣ →* ℂˣ) (ξ : ∀ PP : Pl (I.rec7 l Z).host.E, (kP PP)ˣ →* ℂˣ)
    (hr : B.R.r ≤ (I.rec7 l Z).sp.X'.rank) (g : Formalism.L2.Theta.GA (I.rec7 l Z) (I.rec7 l Z).sp.X') :
    g ∈ levS _ β (Lev.datY (I.rec7 l Z).sp.X'.rank B.R.r B.R.t B.R.m hr Pg Q P' cg ξ Lev.Frm.B) ↔
      ∃ κ : S.U, GlobalTheory.Core.Rk.Top.HasMat g κ.1 := by sorry
