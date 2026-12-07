-- Prove2me | Theorems.hex_c4.hex_e4.Thm_GlobalTheory_eval_center_eq_circleIntegral_shifted_order
-- name    : GlobalTheory.eval_center_eq_circleIntegral_shifted_order
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:21:58.490395+00:00
-- url     : https://prove2.me/theorems/c4e45175-0f66-575f-b76b-faf5db6fed53
-- title:
--   Global Theory: eval center eq circle Integral shifted order
-- statement:
--   The Global Theory construction uses the eval center eq circle Integral shifted order property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvalCenterEqCircleIntegralShiftedOrder.lean#L13-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvalCenterEqCircleIntegralShiftedOrder.lean#L13-L38

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_56.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalCenterEqCircleIntegralShiftedOrder
import Theorems.hex_73.hex_27.Thm_GlobalTheory_Orb_IsGroupCoord_pi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
open GlobalTheory

theorem GlobalTheory.eval_center_eq_circleIntegral_shifted_order : ∀ {X : Type} (s₀ : ℂ) (k k₀ : ℕ) (r : ℝ) (V : Set ℂ) (Eis H H₀ : ℂ → X → ℂ), 0 < r → IsOpen V →
    Metric.closedBall s₀ r ⊆ V → (∀ g, DifferentiableOn ℂ (H · g) V) → (∀ g, DifferentiableOn ℂ (H₀ · g) V) →
    (∀ s ∈ V, s ≠ s₀ → ∀ g, H s g = (s - s₀) ^ k * Eis s g) →
    (∀ s ∈ V, s ≠ s₀ → ∀ g, H₀ s g = (s - s₀) ^ k₀ * Eis s g) →
    ∀ g, H s₀ g = (2 * ↑Real.pi * Complex.I)⁻¹ * circleIntegral (fun z => (z - s₀) ^ ((k : ℤ) - k₀ - 1) * H₀ z g) s₀ r := by sorry
