-- Prove2me | Theorems.hex_ca.hex_1c.Thm_GlobalTheory_ConeSmallMidJBInner_coneI_levi_pt
-- name    : GlobalTheory.ConeSmallMidJBInner.coneI_levi_pt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T12:24:26.762265+00:00
-- url     : https://prove2.me/theorems/ca1c4327-ebca-5436-9887-0817c98a3268
-- title:
--   Cone Small Mid JBInner: cone I levi pt
-- statement:
--   The Cone Small Mid JBInner construction uses the cone I levi pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBStabilizerIdelesHaarFirst.lean#L40-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBStabilizerIdelesHaarFirst.lean#L40-L75

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Definitions.hex_6b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCtIntSub
import Definitions.hex_f9.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DisjointLineMid
import Definitions.hex_48.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NeOfReNe
import Definitions.hex_e3.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsShear
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_c2.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLeftInvariantDual
import Definitions.hex_60.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLeviEvaluationCompatibleStatement
import Definitions.hex_b4.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBEigenStabilizerIntegralStatement
import Definitions.hex_92.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReducedTripleIsotropicPlaneStatement
import Definitions.hex_73.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBStabilizerIdelesHaarThirdStatement
import Definitions.hex_5c.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBStabilizerIdelesHaarFirst
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.ConeSmallMidJB
noncomputable section
open GlobalTheory GlobalTheory.ConeSmallMidJBInner
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ConeSmallMidJBInner.coneI_levi_pt (hKP : GlobalTheory.ThK.KP) {B : Base F E} {a b : ℕ} {G : Geo σ a (b + 2)} {G₁ : Geo σ a b}
    {H : Plane E (b + 2) b} {H' : Plane E (a + (b + 2)) (a + b)} (hC : CfgB B G G₁ H H') {e'}
    (he : IsEv B G.M' G₁.M' H.ι H'.ι (isoB H H') e') (K : Subgroup (UA σ G.V'.J)) (μK : Measure K) (μ : Measure (AE F E)ˣ)
    {X om om' om₁ om₁'} (hT : IsTriple B G X om om') (hT₁ : IsTriple B G₁ X om₁ om₁') {Φ'}
    (hΦ' : Φ' ∈ PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁) (z : ℂ) (h₁ : UA σ G₁.W.J) (m : UA σ G.W.J) (hL : IsLevi H' 1 h₁ m)
    (h : UA σ G.W.J) :
    GlobalTheory.ConeSmall.coneI B G G₁ H H' e' K μK μ X.ν om' om₁' Φ' z (m * h) =
      ∫ k, ∫ l, G₁.M'.I om₁' (e' (G.M'.co.rho B.ψ (shiftB σ H H' l) (om' (k.1, h) Φ'))) h₁ * (X.ν l : ℂ) * ((absE F E l : ℝ) : ℂ) ^ z ∂μ ∂μK := by sorry
