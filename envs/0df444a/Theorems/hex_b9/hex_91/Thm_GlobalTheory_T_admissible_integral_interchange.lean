-- Prove2me | Theorems.hex_b9.hex_91.Thm_GlobalTheory_T_admissible_integral_interchange
-- name    : GlobalTheory.T.admissible_integral_interchange
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:02:45.831036+00:00
-- url     : https://prove2.me/theorems/b99145b0-b0e5-5e0f-a898-e3869a02f464
-- title:
--   T: admissible integral interchange
-- statement:
--   The T construction uses the admissible integral interchange property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdmissibleIntegralInterchangeStatement.lean#L12-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdmissibleIntegralInterchangeStatement.lean#L12-L21

import Mathlib
import Definitions.hex_b7.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleIntegralInterchange
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_58.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleIntegralInterchangeStatement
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
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.admissible_integral_interchange : ∀ (F : Type) [Field F] [NumberField F] (κ : Type) [Fintype κ] (S₁ S₂ : Type) [TopologicalSpace S₁] [SecondCountableTopology S₁]
    [MeasurableSpace S₁] [BorelSpace S₁] [TopologicalSpace S₂] [SecondCountableTopology S₂] [MeasurableSpace S₂] [BorelSpace S₂]
    (μ₁ : Measure S₁) (μ₂ : Measure S₂) [IsFiniteMeasure μ₁] (r : ℕ) (g : Fin r → (κ → FiniteAdeleRing (𝓞 F) F) → ℂ)
    (f : Fin r → S₁ → S₂ → SchwartzMap (κ → mixedEmbedding.mixedSpace F) ℂ),
    (∀ j, g j ∈ SB (κ → FiniteAdeleRing (𝓞 F) F)) →
    (∀ j (T : SchwartzMap (κ → mixedEmbedding.mixedSpace F) ℂ →L[ℂ] ℂ), Continuous (fun p : S₁ × S₂ => T (f j p.1 p.2))) →
    (∀ j (m n : ℕ), ∃ c : S₂ → ℝ, Continuous c ∧ Integrable c μ₂ ∧ ∀ s t, SchwartzMap.seminorm ℂ m n (f j s t) ≤ c t) →
    ∀ L ∈ (adeleClass F).adm κ,
      L (fun y => ∫ s, ∫ t, ∑ j, pureA F (f j s t) (g j) y ∂μ₂ ∂μ₁) = ∫ s, ∫ t, L (∑ j, pureA F (f j s t) (g j)) ∂μ₂ ∂μ₁ := by sorry
