-- Prove2me | Theorems.hex_50.hex_3a.Thm_GlobalTheory_ConeSmallMidJB_jrel_of_slices
-- name    : GlobalTheory.ConeSmallMidJB.jrel_of_slices
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T13:52:35.987279+00:00
-- url     : https://prove2.me/theorems/503a9f09-5a20-5b4a-ac60-b85e883620bb
-- title:
--   Cone Small Mid JB: jrel of slices
-- statement:
--   The Cone Small Mid JB construction uses the jrel of slices property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HaarStabilizerPeriodCaseBFourth.lean#L29-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HaarStabilizerPeriodCaseBFourth.lean#L29-L117

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Definitions.hex_6b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCtIntSub
import Definitions.hex_f9.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DisjointLineMid
import Definitions.hex_48.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NeOfReNe
import Definitions.hex_e3.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsShear
import Definitions.hex_8d.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeMidsetIsotropicVectorStatement
import Definitions.hex_75.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicVectorReductionTripleStatement
import Definitions.hex_e5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBReducedTripleFirstStatement
import Definitions.hex_0d.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBReducedTripleSecondStatement
import Definitions.hex_51.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarIntegralIdeleScalingStatement
import Definitions.hex_7a.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBStabilizerIdelesHaarFirstStatement
import Definitions.hex_eb.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBStabilizerIdelesHaarSecondStatement
import Definitions.hex_3b.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarStabilizerPeriodCaseBFourth
import Theorems.hex_b6.hex_46.Thm_Formalism_FourierDecayAlt_P_LieListProducts_hsum
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory GlobalTheory.ConeSmallMidJB
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ConeSmallMidJB.jrel_of_slices {d d₁ e : ℕ} {W : Spc F E d} {W₁ : Spc F E d₁} {W₂ : Spc F E e}
    {H' : Plane E d d₁} {H₂ : Plane E d₁ e} {emb : UA σ W₁.J → UA σ W.J} {w : UA σ W.J} {nn : AE F E → UA σ W.J}
    {T₁ : Set (UA σ W₁.J)} {κ : ℂ} {ν : @Measure (AE F E) (borel _)} {Gf : UA σ W.J → ℂ}
    {χ χ' : Chr F E} {z z' : ℂ}
    (hS : ∀ (r : (AE F E)ˣ) (φ : AE F E → ℂ), (Integrable (fun c => φ (r.1 * c)) ν ↔ Integrable φ ν) ∧
      ∫ c, φ (r.1 * c) ∂ν = ((absE F E r : ℝ) : ℂ)⁻¹ * ∫ c, φ c ∂ν)
    (hC : ∀ t m, IsLevi (W₁ := W₁) H' t 1 m → ∃ m₂ : UA σ W₁.J, IsLevi (W₁ := W₂) H₂ t 1 m₂ ∧
      ∀ (γ : UA σ W₁.J) c h, w * nn c * emb γ * (m * h) = emb m₂ * (w * nn ((t⁻¹ : (AE F E)ˣ).1 * c) * emb γ * h))
    (hG : ∀ (t t' : (AE F E)ˣ) (m m' : UA σ W₁.J), IsLevi (W₁ := W₂) H₂ t 1 m → IsLevi (W₁ := W₂) H₂ t' 1 m' → ∀ g,
        Gf (emb m' * (emb m * g)) - (χ' t' : ℂ) * ((absE F E t' : ℝ) : ℂ) ^ z' * Gf (emb m * g) -
        (χ t : ℂ) * ((absE F E t : ℝ) : ℂ) ^ z * Gf (emb m' * g) +
        (χ t : ℂ) * ((absE F E t : ℝ) : ℂ) ^ z * ((χ' t' : ℂ) * ((absE F E t' : ℝ) : ℂ) ^ z') * Gf g = 0)
    (hsum : ∀ h, Summable fun γ : T₁ => ‖∫ c, Gf (w * nn c * emb γ.1 * h) ∂ν‖)
    (hint : ∀ h (γ : T₁), Integrable (fun c => Gf (w * nn c * emb γ.1 * h)) ν) :
    GlobalTheory.ConeSmallMid.JRel (W := W) W₁ H' χ (z + 1) χ' (z' + 1)
      (fun h => κ * ∑' γ : T₁, ∫ c, Gf (w * nn c * emb γ.1 * h) ∂ν) := by sorry
