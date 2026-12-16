-- Prove2me | Theorems.hex_6b.hex_ff.Thm_GlobalTheory_QLastCore_oneplace_at
-- name    : GlobalTheory.QLastCore.oneplace_at
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:52:15.975817+00:00
-- url     : https://prove2.me/theorems/6bff7d83-d2a4-5ffa-80f5-db0c6015123f
-- title:
--   QLast Core: oneplace at
-- statement:
--   The QLast Core construction uses the oneplace at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SeeSawLastTwoStepsAllTwistPlaces.lean#L179-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SeeSawLastTwoStepsAllTwistPlaces.lean#L179-L200

import Mathlib
import Definitions.hex_ab.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CosInj
import Definitions.hex_b8.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawTwistPlaceLastTwoStepsStatement
import Definitions.hex_27.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemSupportedSubgroupOfSuppAtSplitPlaceMemStatement
import Definitions.hex_4f.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemIdAtOfSupp
import Definitions.hex_c8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisOFinsetSum
import Definitions.hex_e1.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastSeeSawCombinationsOperatorDatum
import Definitions.hex_42.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaKernelExistsForContinuous
import Definitions.hex_97.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawLastTwoStepsAllTwistPlaces
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_15.hex_bf.Thm_Formalism_FourierDecayAlt_P_AnisotropicColumnSums_gram
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_56.hex_36.Thm_Formalism_FourierDecayAlt_P_CapelliTwoByTwo_gram
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_21.hex_13.Thm_Formalism_L2_SG_Pf_RedConj0Pf_comb
import Theorems.hex_31.hex_61.Thm_Formalism_MainNotions_BridgeLemma_IsOrthogonalProjection_app
import Theorems.hex_a0.hex_81.Thm_Formalism_NormUnitaryCountingLemmas_NMul_comb
import Theorems.hex_f0.hex_e0.Thm_GlobalTheory_KerPow_HasGen_comb
import Theorems.hex_82.hex_66.Thm_GlobalTheory_KerPow_LocGen_comb
import Theorems.hex_d8.hex_91.Thm_GlobalTheory_SelectIdem_LocDvd_comb
import Theorems.hex_39.hex_42.Thm_PI_TermsAtPtFiniteW_LeviW_gram

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SeeSaw GlobalTheory.LocMod GlobalTheory.QPl ValuativeRel
open GlobalTheory.PosOne (toOne Covers TriPos)
open GlobalTheory.IndefiniteRowSideFullHecke.FourierJacobiAverage (app HasTensorVal fl opEFJ IsQuotIntFJ RFJ)
open GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum (IsCO)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.QLastCore

theorem GlobalTheory.QLastCore.oneplace_at {D : D7} {c : Comm D} {v : VCom c} {χ : ℕ → (AE D)ˣ →* Circle} (Q : QAt v χ) (hc : c.Is) (hv : v.Is)
    (j : ℕ) (hj : Q.s = j) (h : j + 2 * 0 + 2 = D.R.m) (hr : c.Lz.rank = 1)
    (hτ : (v.τ j h)ᴴ * ((c.bes j 0 h).L.gram * v.τ j h) = (-(D.host.xi0 * star D.host.xi0)) • c.Lz.gram)
    (s₁ : StepBF c.ψ (c.B j 0 h) (c.J j 0 h)) (hs₁ : s₁.χW = χ j)
    (om : GA D (c.V j) × GA D (c.V (j + 1)) →* Module.End ℂ (WO (c.V j) (c.V (j + 1)) → ℂ)) (hom : s₁.om = om)
    (oma omb) (ha : IsWeilDatumO c.ψ (c.X j) (c.X (j + 1)) (χ j) (χ j) oma)
    (hb : IsWeilDatumO c.ψ (c.X (j + 1)) (c.X (j + 1 + 1)) (χ (j + 1)) (χ (j + 1)) omb)
    (c₁ : WO (c.X j) (c.X (j + 1)) →₀ ℂ) (c₂ : WO (c.X (j + 1)) (c.X (j + 1 + 1)) →₀ ℂ)
    (h₁ : ∀ u ∈ c₁.support, IsHalf (1 - (Q.q.e + cA D Q.q.e)) u) (h₂ : ∀ u ∈ c₂.support, IsHalf (1 - (Q.q.e + cA D Q.q.e)) u)
    (Ψ₁ : WO (c.V j) (c.V (j + 1)) → ℂ) (Ψ₂ : WO (c.V (j + 1)) c.T → ℂ)
    (hΨ₁ : GlobalTheory.FinPl.Vac c.ψ _ _ (v.N j) (v.N (j + 1)) (· = Q.q.v) Ψ₁)
    (hΨ₂ : GlobalTheory.FinPl.Vac c.ψ _ _ (v.N (j + 1)) v.NT (· = Q.q.v) Ψ₂)
    (φ : GA D (c.X j) → ℂ) (hφ : IsContAut (c.X j) φ) (α : Q.Ch j) (u : Q.Ch (j + 1 + 1)) :
    (Q.idx (j + 1) : ℂ) • c.bl j oma omb φ (biComb c.ψ _ _ _ c₁ c₂ (c.lst j h (v.τ j h) s₁
      (∑ g ∈ (Q.εL j α).support, Q.εL j α g • om (g, 1) (comb c.ψ _ _ (Q.eL j) Ψ₁)) (comb c.ψ _ _ (Q.eT j h) Ψ₂))) =
      ∑ y, Q.wt (j + 1) y • c.bl j oma omb φ (biComb c.ψ _ _ _ (aconv [c₁, Q.dL j α y]) (aconv [c₂, Q.dL (j + 1) y u])
        (c.lst j h (v.τ j h) s₁ Ψ₁ Ψ₂)) := by sorry
