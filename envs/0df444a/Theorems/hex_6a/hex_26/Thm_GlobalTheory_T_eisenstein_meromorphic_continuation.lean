-- Prove2me | Theorems.hex_6a.hex_26.Thm_GlobalTheory_T_eisenstein_meromorphic_continuation
-- name    : GlobalTheory.T.eisenstein_meromorphic_continuation
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:07:35.655465+00:00
-- url     : https://prove2.me/theorems/6a260f6a-e6f1-59e0-a3fd-5ef51f901d4b
-- title:
--   T: eisenstein meromorphic continuation
-- statement:
--   The T construction uses the eisenstein meromorphic continuation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EisensteinMeromorphicContinuationStatement.lean#L13-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EisensteinMeromorphicContinuationStatement.lean#L13-L24

import Mathlib
import Definitions.hex_40.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinMeromorphicContinuation
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Definitions.hex_d4.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinMeromorphicContinuationStatement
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

theorem GlobalTheory.T.eisenstein_meromorphic_continuation : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
    {J : Matrix (Fin n) (Fin n) E} (b : ℕ) (Eis : ℂ → UA σ J → ℂ), GlobalTheory.ConeSmallCT.EisGood b Eis →
    (∀ s₀ : ℂ, ∀ γ ∈ ratU σ J, ∀ g, ∀ᶠ s in 𝓝[≠] s₀, Eis s (γ * g) = Eis s g) →
    (∀ s₀ : ℂ, ∀ᶠ s in 𝓝[≠] s₀, Measurable (Eis s)) →
    (∀ s₀ : ℂ, ∃ (k : ℕ) (r : ℝ) (Hol : ℂ → UA σ J → ℂ) (C : ℝ) (N : ℕ), 0 < r ∧
      (∀ s ∈ Metric.ball s₀ r, s ≠ s₀ → ∀ g, Hol s g = (s - s₀) ^ k * Eis s g) ∧
      (∀ g, DifferentiableOn ℂ (Hol · g) (Metric.ball s₀ r)) ∧
      (∀ s ∈ Metric.ball s₀ r, ∀ g, ‖Hol s g‖ ≤ C * (qht g : ℝ) ^ N) ∧ ∀ s ∈ Metric.ball s₀ r, Measurable (Hol s)) ∧
    ∃ (r C : ℝ) (N : ℕ), 0 < r ∧ (∀ g, DifferentiableOn ℂ (Eis · g) (Metric.ball (-((((b + 2 : ℕ) : ℂ) - 1) / 2)) r)) ∧
      (∀ s ∈ Metric.ball (-((((b + 2 : ℕ) : ℂ) - 1) / 2)) r, ∀ g, ‖Eis s g‖ ≤ C * (qht g : ℝ) ^ N) ∧
      ∀ s ∈ Metric.ball (-((((b + 2 : ℕ) : ℂ) - 1) / 2)) r, Measurable (Eis s) := by sorry
