-- Prove2me | Theorems.hex_c6.hex_49.Thm_GlobalTheory_ConeSmallMidJBInner_jb_inner
-- name    : GlobalTheory.ConeSmallMidJBInner.jb_inner
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T12:15:20.278727+00:00
-- url     : https://prove2.me/theorems/c6490b81-2b77-580a-9e1d-81f36b76573b
-- title:
--   Cone Small Mid JBInner: jb inner
-- statement:
--   The Cone Small Mid JBInner construction uses the jb inner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBStabilizerIdelesHaarFirst.lean#L77-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBStabilizerIdelesHaarFirst.lean#L77-L142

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
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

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

theorem GlobalTheory.ConeSmallMidJBInner.jb_inner : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a b : ℕ) (G : Geo σ a (b + 2)) (G₁ : Geo σ a b) (H : Plane E (b + 2) b) (H' : Plane E (a + (b + 2)) (a + b)), CfgB B G G₁ H H' →
    ∀ e', IsEv B G.M' G₁.M' H.ι H'.ι (isoB H H') e' → ∀ (K : Subgroup (UA σ G.V'.J)) (μK : Measure K) (μ : Measure (AE F E)ˣ),
    IsStab B K → μK.IsHaarMeasure → μ.IsHaarMeasure →
    ∀ X om om' om₁ om₁', IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' →
    ∀ Φ' ∈ PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁, ∀ (V : Spc F E a) (V' : Spc F E b) (W₁' : Spc F E (a + b)), IsTriple B (reG G₁ V V' W₁') X om₁ om₁' →
    ∀ (e : ℕ) (W₂ : Spc F E e) (H₂ : Plane E (a + b) e) (i₀ i₁ : ℕ), H₂.IsAdapted σ B (reG G₁ V V' W₁').W W₂ i₀ i₁ → ∀ emb : UA σ G₁.W.J → UA σ G.W.J, (∀ h₁, IsLevi H' 1 h₁ (emb h₁)) →
    ∃ s₁ : ℝ, ∀ s : ℂ, s₁ < s.re → ∃ Gf : UA σ G.W.J → ℂ,
      (∀ g, IsCT H₂ (fun h₁ => (GlobalTheory.ConeSmall.coneI B G G₁ H H' e' K μK μ X.ν om' om₁' Φ' (s + ((a : ℂ) + 1) / 2)) (emb h₁ * g)) (fun h₁ => Gf (emb h₁ * g))) ∧
      (∀ (t t' : (AE F E)ˣ) (m m' : UA σ G₁.W.J), IsLevi (W₁ := W₂) H₂ t 1 m → IsLevi (W₁ := W₂) H₂ t' 1 m' → ∀ g,
        Gf (emb m' * (emb m * g)) - (X.β t' : ℂ) * ((absE F E t' : ℝ) : ℂ) ^ (((a : ℕ) : ℂ) / 2) * Gf (emb m * g) -
        (X.α t : ℂ) * ((absE F E t : ℝ) : ℂ) ^ (((b : ℕ) : ℂ) / 2) * Gf (emb m' * g) +
        (X.α t : ℂ) * ((absE F E t : ℝ) : ℂ) ^ (((b : ℕ) : ℂ) / 2) * ((X.β t' : ℂ) * ((absE F E t' : ℝ) : ℂ) ^ (((a : ℕ) : ℂ) / 2)) * Gf g = 0) ∧
      (∀ (t t' : (AE F E)ˣ) (m m' : UA σ G₁.W.J), IsLevi (W₁ := W₂) H₂ t 1 m → IsLevi (W₁ := W₂) H₂ t' 1 m' → ∀ g,
        Gf (emb m' * (emb m * g)) - (X.α t' : ℂ) * ((absE F E t' : ℝ) : ℂ) ^ (((b : ℕ) : ℂ) / 2) * Gf (emb m * g) -
        (X.β t : ℂ) * ((absE F E t : ℝ) : ℂ) ^ (((a : ℕ) : ℂ) / 2) * Gf (emb m' * g) +
        (X.β t : ℂ) * ((absE F E t : ℝ) : ℂ) ^ (((a : ℕ) : ℂ) / 2) * ((X.α t' : ℂ) * ((absE F E t' : ℝ) : ℂ) ^ (((b : ℕ) : ℂ) / 2)) * Gf g = 0) := by sorry
