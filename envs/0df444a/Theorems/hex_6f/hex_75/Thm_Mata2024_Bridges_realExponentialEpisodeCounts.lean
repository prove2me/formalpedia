-- Prove2me | Theorems.hex_6f.hex_75.Thm_Mata2024_Bridges_realExponentialEpisodeCounts
-- name    : Mata2024.Bridges.realExponentialEpisodeCounts
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T17:46:31.032087+00:00
-- url     : https://prove2.me/theorems/6f7573dc-261e-5577-89d3-9bbce3f9bdb7
-- title:
--   realExponentialEpisodeCounts
-- statement:
--   Expected cumulative count at an independent exponential clock is the discounted expectation series.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
noncomputable section
open scoped Classical
set_option autoImplicit false

theorem Mata2024.Bridges.realExponentialEpisodeCounts {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (q : ℝ) (hq : 0<q) (A : ℕ→Ω→WithTop ℝ≥0)
    (hmA : ∀ n,Measurable (fun ω => (A n ω:ℝ≥0∞)))
    (hs : Summable (fun n => ∫ ω,disc q (A n ω) ∂P)) :
    let G (z : Ω×ℝ) := ∑' n,@ite ℝ≥0∞ ((A n z.1:ℝ≥0∞) ≤ (z.2.toNNReal:ℝ≥0∞))
      (LinearOrder.toDecidableLE (α:=ℝ≥0∞) (A n z.1) (z.2.toNNReal:ℝ≥0∞)) 1 0
    let μ := P.prod (expMeasure q)
    Measurable G ∧ (∀ᵐ z ∂μ,G z≠⊤) ∧ Integrable (fun z => (G z).toReal) μ ∧
      (∫ z,(G z).toReal ∂μ)=∑' n,∫ ω,disc q (A n ω) ∂P := by sorry
