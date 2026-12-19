-- Prove2me | Theorems.hex_77.hex_0b.Thm_GlobalTheory_ThK_ConeV_coneV
-- name    : GlobalTheory.ThK.ConeV.coneV
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T23:20:32.768999+00:00
-- url     : https://prove2.me/theorems/770b1c50-b367-59cd-bbd7-9ed6f5588fc7
-- title:
--   Cone V: cone V
-- statement:
--   The Cone V construction uses the cone V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBExistsNonzeroCoefficient.lean#L34-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBExistsNonzeroCoefficient.lean#L34-L91

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_43.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneEvaluationConstantStatement
import Definitions.hex_45.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBTripleConstantTermStatement
import Definitions.hex_24.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicVectorRationalOrbitStatement
import Definitions.hex_2e.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBTripleIntegralStatement
import Definitions.hex_55.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBTripleVanishingStatement
import Definitions.hex_61.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBExistsNonzeroCoefficient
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
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.ConeV
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThK.ConeV.coneV : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a b : ℕ) (G : Geo σ a (b + 2)) (G₁ : Geo σ a b) (H : Plane E (b + 2) b) (H' : Plane E (a + (b + 2)) (a + b)), CfgB B G G₁ H H' → ∀ e, IsEv B G.M G₁.M 1 H'.ι (iso0 a H') e → ∃ C₀ : ℂ, C₀ ≠ 0 ∧ ∀ X om om' om₁ om₁', IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' → ∀ Φ ∈ PolData B G.M, ∃ (c : UA σ G.V.J → UA σ G.W.J → ℂ) (A₁ : UA σ G.W.J → ℂ), (∀ g, IsCT H' (theta om Φ g) (c g)) ∧ HasLaw G₁.W H' X.α (((b + 2 : ℕ) : ℝ) / 2) A₁ ∧ ∀ h, IntegrableOn (fun g => c g h - C₀ * thetaSum F (e (om (g, h) Φ))) G.M.dom G.M.μ ∧ ∫ g in G.M.dom, (c g h - C₀ * thetaSum F (e (om (g, h) Φ))) ∂G.M.μ = A₁ h := by sorry
