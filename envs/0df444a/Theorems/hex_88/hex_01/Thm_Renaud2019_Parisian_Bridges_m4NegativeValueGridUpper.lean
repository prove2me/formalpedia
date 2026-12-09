-- Prove2me | Theorems.hex_88.hex_01.Thm_Renaud2019_Parisian_Bridges_m4NegativeValueGridUpper
-- name    : Renaud2019.Parisian.Bridges.m4NegativeValueGridUpper
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:07:42.590506+00:00
-- url     : https://prove2.me/theorems/88010794-0acc-5978-9231-cfa9c644e862
-- title:
--   Negative value grid upper
-- statement:
--   An arbitrary negative-start policy is dominated by the common weighted recovery factor times zero-start value. Each approximation uses the actual history-dependent grid, not a deterministically restarted version of the original policy.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- An arbitrary negative-start policy is dominated by the common
weighted recovery factor times zero-start value. Each approximation
uses the actual history-dependent grid, not a deterministically
restarted version of the original policy. -/

theorem Renaud2019.Parisian.Bridges.m4NegativeValueGridUpper {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (x p q : ℝ) (hx : x ≤ 0) (hp : 0 < p) (hq : 0 ≤ q)
    (V : ℕ → ℕ → ℝ → ℝ≥0∞) (hV : ∀ n i, Measurable (V n i) ∧ Monotone (V n i))
    (hBound : ∀ n, V n 0 0 ≤ optimalValue L p q 0) :
    let N (n : ℕ) := (n+1)*(2:ℕ)^n
    let h (n : ℕ) : ℝ≥0 := ((2:ℝ≥0)^n)⁻¹
    (∀ n i, i < N n → ∀ z a : ℝ, 0 ≤ a → a ≤ max 0 z →
      ENNReal.ofReal a + (∫⁻ ω, ENNReal.ofReal (Real.exp
        (-q*(h n:ℝ)-p*(negativeOccupation (fun t ξ => z-a+L.X t ξ) (h n) ω).toReal)) *
          V n (i+1) (z-a+L.X (h n) ω) ∂P) ≤ V n i z) →
    optimalValue L p q x ≤ killedUpValue L p q x 0 * optimalValue L p q 0 := by sorry
