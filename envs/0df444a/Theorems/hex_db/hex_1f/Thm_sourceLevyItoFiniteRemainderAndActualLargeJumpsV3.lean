-- Prove2me | Theorems.hex_db.hex_1f.Thm_sourceLevyItoFiniteRemainderAndActualLargeJumpsV3
-- name    : sourceLevyItoFiniteRemainderAndActualLargeJumpsV3
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T16:57:18.190012+00:00
-- url     : https://prove2.me/theorems/db1fe0fd-3592-4c63-a528-89e60af63228
-- title:
--   Lévy–Itô splitting with an integrable normalized remainder and the genuine large-jump exponent
-- statement:
--   Apply the corrected Lévy–Itô decomposition to the supplied triplet. Group the Gaussian and compensated small-jump paths using independence of the three path-valued components. The remainder has an integrable time-one value and its normalized paths are eventually bounded by the finite-mean strong law applied to both components. Characteristic functions identify every time marginal, and independent stationary increments identify the entire original path law.
-- source:
--   Kyprianou (2006), Chapter 7, Theorem 7.2; Lévy–Itô decomposition

import Mathlib
import Theorems.hex_56.hex_c9.Thm_Kyprianou_Ch06_Bridges_tripletToPublished
import Theorems.hex_df.hex_ab.Thm_Kyprianou_levyItoDecompositionCorrected
import Theorems.hex_e9.hex_1e.Thm_Kyprianou_Ch02_aemeasurableWholePathOfIsLevyProcessV1
import Theorems.hex_ec.hex_ab.Thm_Kyprianou_Ch02_levyWholePathLawEqOfMarginalLawsV1
import Theorems.hex_a5.hex_44.Thm_Kyprianou_Ch06_realLevyComponentsToPublished
import Theorems.hex_06.hex_f9.Thm_Kyprianou_Ch06_zeroTimeNormalisationAeEq
import Theorems.hex_1f.hex_b6.Thm_LevyStochCalc_Brownian_BrownianMotion_hasLaw_eval_readable
import Theorems.hex_5c.hex_06.Thm_Kyprianou_largeJumpProcessLevy
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_d7.hex_da.Thm_Kyprianou_Ch07_finiteMeanContinuousTimeLevyStrongLaw
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem sourceLevyItoFiniteRemainderAndActualLargeJumpsV3
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (b : ℝ) (σ2 : NNReal) (nu : Measure ℝ)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hT : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b σ2 nu) :
    ∃ (Ξ : Type) (m : MeasurableSpace Ξ),
      letI := m
      ∃ (Q : Measure Ξ) (pQ : IsProbabilityMeasure Q), letI := pQ
      ∃ (R L : NNReal → Ξ → ℝ),
        (∀ t, Measurable (R t)) ∧ IsLevyProcess L Q ∧
        IndepFun (fun w t => R t w) (fun w t => L t w) Q ∧
        Integrable (R 1) Q ∧
        (∀ᵐ w ∂Q, ∀ t, ContinuousWithinAt (fun s => R s w) (Ici t) t) ∧
        (∀ᵐ w ∂Q, ∃ K : ℝ, ∀ᶠ t : NNReal in atTop, |R t w/(t:ℝ)| ≤ K) ∧
        P.map (fun w t => X t w) = Q.map (fun w t => R t w + L t w) ∧
        ∀ t : NNReal, ∀ ξ : ℝ, charFun (Q.map (L t)) ξ =
        Complex.exp (((t:ℝ):ℂ) * ∫ x in {x : ℝ | 1 ≤ |x|},
          (Complex.exp (Complex.I * (((ξ*x : ℝ):ℂ))) - 1) ∂nu) := by
  sorry
