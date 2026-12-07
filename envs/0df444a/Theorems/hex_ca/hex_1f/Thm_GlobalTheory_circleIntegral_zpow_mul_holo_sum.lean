-- Prove2me | Theorems.hex_ca.hex_1f.Thm_GlobalTheory_circleIntegral_zpow_mul_holo_sum
-- name    : GlobalTheory.circleIntegral_zpow_mul_holo_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:22:43.361753+00:00
-- url     : https://prove2.me/theorems/ca1f5776-ecd4-5677-8855-61163f04840b
-- title:
--   Global Theory: circle Integral zpow mul holo sum
-- statement:
--   The Global Theory construction uses the circle Integral zpow mul holo sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CircleIntegralZpowMulHoloMulEqSum.lean#L12-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CircleIntegralZpowMulHoloMulEqSum.lean#L12-L76

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_75.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CircleIntegralZpowMulHoloMulEqSum
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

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

theorem GlobalTheory.circleIntegral_zpow_mul_holo_sum {X : Type} (s₀ : ℂ) (r : ℝ) (V : Set ℂ)
    (Φ : ℂ → X → ℂ) (hr : 0 < r) (hV : IsOpen V) (hball : Metric.closedBall s₀ r ⊆ V)
    (hΦ : ∀ g, DifferentiableOn ℂ (Φ · g) V) :
    ∀ n : ℕ, ∀ (χ : ℂ → ℂ) (j : ℤ), DifferentiableOn ℂ χ V → (-j).toNat = n →
    ∃ c : ℕ → ℂ, ∀ g, circleIntegral (fun z => (z - s₀) ^ j * (χ z * Φ z g)) s₀ r =
      ∑ i ∈ Finset.range (-j).toNat, c i * circleIntegral (fun z => (z - s₀) ^ (j + i) * Φ z g) s₀ r := by sorry
