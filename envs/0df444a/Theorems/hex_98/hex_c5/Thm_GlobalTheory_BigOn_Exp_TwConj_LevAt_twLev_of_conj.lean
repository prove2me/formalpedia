-- Prove2me | Theorems.hex_98.hex_c5.Thm_GlobalTheory_BigOn_Exp_TwConj_LevAt_twLev_of_conj
-- name    : GlobalTheory.BigOn.Exp.TwConj.LevAt.twLev_of_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:25:41.957478+00:00
-- url     : https://prove2.me/theorems/98c572bd-6da4-55c4-a8e3-610451a88bd6
-- title:
--   Lev At: tw Lev of conj
-- statement:
--   The Lev At construction uses the tw Lev of conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjIdealEqCP.lean#L91-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjIdealEqCP.lean#L91-L144

import Mathlib
import Definitions.hex_e1.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasTuplesOfLaws
import Definitions.hex_7f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowWeightStatement
import Definitions.hex_a2.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistCharacterOfArtin
import Definitions.hex_68.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharPowPrimeOrderEmbeddingsDifferByCoprimePower
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_0b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOfStarEq
import Definitions.hex_60.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjIdealEqCP
import Theorems.hex_d9.hex_44.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_ch
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
open Formalism.IndefR.FWT GlobalTheory.BigTop GlobalTheory.OntoChain GlobalTheory.RealIndexBound GlobalTheory.OnTies GlobalTheory.SeriesTie
open GlobalTheory.BigOn GlobalTheory.BigOn.Exp Formalism.L2.Theta GlobalTheory.ExportSeries GlobalTheory.ConjTwist Formalism.IndefR.Lev
open GlobalTheory.BigOn.Exp.TwConj GlobalTheory.IdemSupport
open Formalism.L2.Host (HChar IsDelta IsPsi)
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.BigOn GlobalTheory.BigOn.Exp GlobalTheory.BigOn.Exp.TwConj GlobalTheory.BigOn.Exp.TwConj.LevAt
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]

theorem GlobalTheory.BigOn.Exp.TwConj.LevAt.twLev_of_conj {R : RealDat D A Ks} (hL : R.toLevCh.Is A.μ0) (hF : R.IsFam) (hG : QGuard R) (t : T0)
    {χ : HChar D.host.E} {xi : (AE D)ˣ →* Circle} {Q : Finset (Pl D.host.E)} {ch : Set (Pl D.host.E)} (hch : IsChoice ch)
    (hQ : ∀ P ∈ Q, P ∈ ch) (hc : ∀ P, (P ∈ Q ∨ cP P ∈ Q) ↔ (P ∈ R.Q t ∨ cP P ∈ R.Q t))
    (hde : ∀ p ∈ ({D.host.pde, D.host.pde'} : Set ℕ), ∀ P ∈ Q, ((p : ℕ) : 𝓞 D.host.E) ∈ P.asIdeal → P ∈ R.Q t)
    (h1 : ChrEq xi χ) (h2 : ∃ n : ℕ, 0 < n ∧ χ.OrderDvd n) (h3 : χ.TrivOn D.host.F) (h4 : ∀ v, χ.TameAt v)
    (h5 : ∀ v, χ.UnrAt v ↔ (R.xiH t).UnrAt v)
    (h6 : ∀ v, (R.xiH t).UnrAt v → ∃ y : D.what₂.LL, D.what₂.embLL y * ((R.xiH t).val v : ℂˣ) = (χ.val v : ℂˣ)) :
    ∃ xiR, TwLev R χ xi Q xiR := by sorry
