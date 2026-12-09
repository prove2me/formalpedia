-- Prove2me | Theorems.hex_77.hex_e4.Thm_Renaud2019_Parisian_Bridges_zeroScaleNoFlat
-- name    : Renaud2019.Parisian.Bridges.zeroScaleNoFlat
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T02:19:04.680593+00:00
-- url     : https://prove2.me/theorems/77e4dbf7-bc17-514c-b250-6d214e42c16a
-- title:
--   The zero-discount scale has no finite right plateau
-- statement:
--   Use the BV jump-gap Volterra proof, or in UV rule out the implied deterministic lower bound through the conflicting exponential exponent gaps.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_3b.hex_e7.Thm_Renaud2019_Parisian_Bridges_bvZeroScaleNoFlat
import Theorems.hex_15.hex_d1.Thm_Renaud2019_Parisian_Bridges_uvScaleFlatForcesMarginalLowerBound
import Theorems.hex_ff.hex_72.Thm_Renaud2019_Parisian_Bridges_marginalLowerBoundGivesNonnegative
import Theorems.hex_28.hex_eb.Thm_Renaud2019_Parisian_Bridges_nonnegativeMarginalsMonotoneContinuous
import Theorems.hex_bb.hex_9b.Thm_Renaud2019_Parisian_Bridges_monotoneContinuousPsiIdentity
import Theorems.hex_24.hex_b3.Thm_Renaud2019_Parisian_Bridges_uvPsiStrictExponentialGap
import Theorems.hex_e5.hex_05.Thm_AvramDividend_Classical_scaleFunction_strict_pos_of_unbounded_variation
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- The exact zero-discount scale of a nonmonotone spectrally negative risk
process rises beyond every finite reserve. The BV proof is the renewal jump
gap; the unbounded-variation proof rules out an induced uniform lower bound
of the underlying marginals by their strictly positive Laplace exponent gap. -/

theorem Renaud2019.Parisian.Bridges.zeroScaleNoFlat {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (W : ℝ → ℝ) (hW : IsScaleFunction L 0 W)
    (hLarge : ∃ t : ℝ, 0 ≤ t ∧ ∀ s ≥ t, 0 < L.ψ s) :
    ∀ x ≥ 0, ∃ t, x < t ∧ W x < W t := by sorry
