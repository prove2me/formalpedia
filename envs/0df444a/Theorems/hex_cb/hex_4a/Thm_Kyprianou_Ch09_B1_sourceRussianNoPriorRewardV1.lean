-- Prove2me | Theorems.hex_cb.hex_4a.Thm_Kyprianou_Ch09_B1_sourceRussianNoPriorRewardV1
-- name    : Kyprianou.Ch09.B1.sourceRussianNoPriorRewardV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T20:20:47.631933+00:00
-- url     : https://prove2.me/theorems/cb4a355d-bcaa-584a-af65-19134343ca22
-- title:
--   The drawdown occupation payoff vanishes before first entry
-- statement:
--   Restricting the exponential-clock occupation integral to times strictly after the actual first strict drawdown loses no reward, including when the first time is zero.
-- source:
--   Kyprianou (2006), Chapter 9, original-measure Russian-option resolvent.

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Mathlib.Probability.Distributions.Exponential
import Theorems.hex_69.hex_bf.Thm_AvramDividend_Classical_avram_ws01e_b_expMeasure_strict_survival_real
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch09.B1

/-- Before the source's actual first strict drawdown, the clock payoff
is zero. The contact-time singleton is null for the exponential clock,
so discarding the full pre-contact interval loses no reward. -/

theorem Kyprianou.Ch09.B1.sourceRussianNoPriorRewardV1 {Ω : Type} (X : ℝ≥0 → Ω → ℝ) (w : Ω) (q x z : ℝ)
    (hq : 0 < q) (T : ℝ≥0)
    (hT : firstStrictReflectedAbove X x z w = (T : WithTop ℝ≥0))
    (K : ℝ → ℝ≥0∞)
    (hK : ∀ t > 0, K t = if z <
      max x (sSup ((fun u : ℝ≥0 => X u w) '' Icc 0 t.toNNReal)) - X t.toNNReal w
      then ENNReal.ofReal (Real.exp (max x (sSup ((fun u : ℝ≥0 => X u w) '' Icc 0 t.toNNReal))))
      else 0) :
    (∫⁻ t in Ioi (T : ℝ), K t ∂expMeasure q) = ∫⁻ t, K t ∂expMeasure q := by sorry
