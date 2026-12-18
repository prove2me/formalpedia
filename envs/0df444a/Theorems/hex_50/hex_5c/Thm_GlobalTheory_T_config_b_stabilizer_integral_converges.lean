-- Prove2me | Theorems.hex_50.hex_5c.Thm_GlobalTheory_T_config_b_stabilizer_integral_converges
-- name    : GlobalTheory.T.config_b_stabilizer_integral_converges
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:44:25.718329+00:00
-- url     : https://prove2.me/theorems/505c297f-de8e-53c9-997c-800d7237fb39
-- title:
--   T: config b stabilizer integral converges
-- statement:
--   The T construction uses the config b stabilizer integral converges property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBStabilizerIntegralConvergesStatement.lean#L11-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBStabilizerIntegralConvergesStatement.lean#L11-L18

import Mathlib
import Definitions.hex_78.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBStabilizerIntegralConverges
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_55.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBStabilizerIntegralConvergesStatement
import Theorems.hex_11.hex_33.Thm_GlobalTheory_DoubleCosetComm_InDC_theta
import Theorems.hex_7e.hex_56.Thm_GlobalTheory_PairingLevels_Rep_theta
import Theorems.hex_0f.hex_fb.Thm_GlobalTheory_RatWeilOp_IsOp_theta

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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.config_b_stabilizer_integral_converges : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a b : ℕ) (G : Geo σ a (b + 2)) (G₁ : Geo σ a b)
    (H : Plane E (b + 2) b) (H' : Plane E (a + (b + 2)) (a + b)), CfgB B G G₁ H H' →
    ∀ e', IsEv B G.M' G₁.M' H.ι H'.ι (isoB H H') e' → ∀ (K : Subgroup (UA σ G.V'.J)) (μK : Measure K) (μ : Measure (AE F E)ˣ), IsStab B K → μK.IsHaarMeasure → μ.IsHaarMeasure →
      ∀ X om om' om₁ om₁', IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' →
      ∀ Φ' ∈ PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁, ∀ h h₁,
        ∫ g in G₁.M'.dom, (∫ k, ∫ l, theta om₁' (e' (G.M'.co.rho B.ψ (shiftB σ H H' l) (om' (k.1, h) Φ'))) g h₁ * (X.ν l : ℂ) * ((absE F E l : ℝ) : ℂ) ^ ((a - (b + 2)) / 2 + 1) ∂μ ∂μK) ∂G₁.M'.μ =
          ∫ k, ∫ l, G₁.M'.I om₁' (e' (G.M'.co.rho B.ψ (shiftB σ H H' l) (om' (k.1, h) Φ'))) h₁ * (X.ν l : ℂ) * ((absE F E l : ℝ) : ℂ) ^ ((a - (b + 2)) / 2 + 1) ∂μ ∂μK := by sorry
