-- Prove2me | Theorems.hex_ac.hex_36.Thm_GlobalTheory_CtLocFac_fac
-- name    : GlobalTheory.CtLocFac.fac
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:34:18.11179+00:00
-- url     : https://prove2.me/theorems/ac367b3c-2986-5fbc-be00-58891e569dfc
-- title:
--   Ct Loc Fac: fac
-- statement:
--   The Ct Loc Fac construction uses the fac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentIntegralAdaptedPlane.lean#L74-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentIntegralAdaptedPlane.lean#L74-L174

import Mathlib
import Definitions.hex_96.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAbsEEqZero
import Definitions.hex_1b.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftLeftInvariant
import Definitions.hex_20.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilConvergenceOfKernelStatement
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_ec.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzFinitePureTensors
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_4e.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentFundamentalDomainConstantTermStatement
import Definitions.hex_5f.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegralInvariantFirstGroupStatement
import Definitions.hex_7c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentConstantTermThetaStatement
import Definitions.hex_65.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentIntegralAdaptedPlane
import Theorems.hex_92.hex_49.Thm_GlobalTheory_SiegelDense_unip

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
open GlobalTheory.CtLocFac

theorem GlobalTheory.CtLocFac.fac : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), IsTriple B G X om om' → ∀ (d₁ : ℕ) (W₁ : Spc F E d₁) (H' : Plane E (a + a') d₁) (i₀ i₁ : ℕ), H'.IsAdapted σ B G.W W₁ i₀ i₁ → ∀ Φ ∈ PolData B G.M, ∀ (μ : Measure (unip σ G.W H')) (𝓕 : Set (unip σ G.W H')), μ.IsHaarMeasure → IsFundamentalDomain ((ratU σ G.W.J).subgroupOf (unip σ G.W H')) 𝓕 μ → μ 𝓕 = 1 → ∀ (v : Pl F) (g : UA σ G.W.J), ∃ (n : ℕ) (ψ : Fin n → (Fin a × Fin (a + a') → Fv F v) → ℂ) (ℓ : Fin n → ((Fin a × Fin (a + a') → Fv F v) → ℂ) →ₗ[ℂ] ℂ), (∀ j, ψ j ∈ SB (Fin a × Fin (a + a') → Fv F v)) ∧ (∀ j, augAt om v ≤ LinearMap.ker (ℓ j)) ∧ (∀ j, ∀ u ∈ unip σ G.W H', u ∈ UAt σ G.W (evFin F v) → ∀ φ ∈ SB (Fin a × Fin (a + a') → Fv F v), ∀ φ₁ ∈ SB (Fin a × Fin (a + a') → Fv F v), Acts (evFin F v) (om (1, u)) φ φ₁ → ℓ j φ₁ = ℓ j φ) ∧ ∀ m ∈ UAt σ G.W (evFin F v), ∃ ψ₁ : Fin n → (Fin a × Fin (a + a') → Fv F v) → ℂ, (∀ j, ψ₁ j ∈ SB (Fin a × Fin (a + a') → Fv F v) ∧ Acts (evFin F v) (om (1, m)) (ψ j) (ψ₁ j)) ∧ GlobalTheory.CtTyp.ctf H' μ 𝓕 (G.M.I om Φ) (m * g) = ∑ j, ℓ j (ψ₁ j) := by sorry
