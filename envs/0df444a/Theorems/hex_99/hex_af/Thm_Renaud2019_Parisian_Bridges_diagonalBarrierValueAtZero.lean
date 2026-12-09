-- Prove2me | Theorems.hex_99.hex_af.Thm_Renaud2019_Parisian_Bridges_diagonalBarrierValueAtZero
-- name    : Renaud2019.Parisian.Bridges.diagonalBarrierValueAtZero
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T02:25:18.54025+00:00
-- url     : https://prove2.me/theorems/99af7335-2a0f-5978-8155-e3def5096aa7
-- title:
--   The diagonal formula extends to the zero barrier
-- statement:
--   Pass to the limit along strictly positive barriers tending down to zero, using right continuity of the scale derivative expression.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_b6.hex_6e.Thm_Renaud2019_Parisian_Bridges_barrierCashRightLimitAtZero
import Mathlib.Analysis.SpecificLimits.Basic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.diagonalBarrierValueAtZero {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (p q : ℝ) (hp : 0 ≤ p) (hPol : ∀ b ≥ 0, IsParisianPolicy L b (barrierStrategy L b b))
    (Z g : ℝ → ℝ) (hZ : Continuous Z) (hg : ContinuousWithinAt g (Ici 0) 0) (hg0 : g 0 ≠ 0)
    (hPos : ∀ b > 0, occupationPolicyValue L p q b (barrierStrategy L b b) =
      ENNReal.ofReal (Z b/g b)) :
    occupationPolicyValue L p q 0 (barrierStrategy L 0 0) = ENNReal.ofReal (Z 0/g 0) := by sorry
