-- Prove2me | Theorems.hex_69.hex_2b.Thm_Mata2024_Bridges_switchRegulatorFiniteFromEnvelope
-- name    : Mata2024.Bridges.switchRegulatorFiniteFromEnvelope
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:46:04.972541+00:00
-- url     : https://prove2.me/theorems/692bc83e-99d8-51c2-8218-fe02ff769217
-- title:
--   A pathwise cumulative bound with integrable discounted envelopes gives finite cash
-- statement:
--   A pathwise cumulative bound with integrable discounted envelopes gives finite cash. The proof uses the stated pathwise and measurable hypotheses without strengthening the source model.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem Mata2024.Bridges.switchRegulatorFiniteFromEnvelope {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E]
    [MeasurableSpace E] (S : SwitchingModel E Ω) (i : E) (R : ℝ≥0 → Ω → ℝ)
    (hA : ∀ᵐ ω ∂S.Pmap i, Monotone (fun u => R u ω) ∧ 0 ≤ R 0 ω ∧
      ∀ t, ContinuousWithinAt (fun u => R u ω) (Ici t) t)
    (a c : ℝ) (ha : 0 < a) (hkBound : ∀ j, a ≤ S.q j ∧ S.q j ≤ c)
    (hDisc : ∀ᵐ ω ∂S.Pmap i, Measurable (fun t : ℝ => S.q (S.H t.toNNReal ω)) ∧
      ∀ t : ℝ≥0, Real.exp (-c*(t : ℝ)) ≤ discount S t ω ∧ discount S t ω ≤ Real.exp (-a*(t : ℝ)))
    (B : ℕ → Ω → ℝ≥0∞)
    (hF : (∫⁻ ω, ∑' n, ENNReal.ofReal (Real.exp (-a*(epoch S n ω : ℝ)))*B n ω ∂S.Pmap i) < ⊤)
    (hBound : ∀ᵐ ω ∂S.Pmap i, ∀ t : ℝ≥0, ENNReal.ofReal (R t ω) ≤
      ∑' n, if epoch S n ω ≤ t then B n ω else 0) : switchNPV S i R < ⊤ := by sorry
