-- Prove2me | Theorems.hex_b6.hex_87.Thm_Kyprianou_Ch10_LampertiRepair_locally_bounded_right_continuous_martingale_in_right_filtration
-- name    : Kyprianou.Ch10.LampertiRepair.locally_bounded_right_continuous_martingale_in_right_filtration
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T05:23:46.661913+00:00
-- url     : https://prove2.me/theorems/b687d5e0-c328-537c-a514-bdbba0e90df9
-- title:
--   Right-continuous martingales stay martingales in the right continuation of their filtration
-- statement:
--   A right-history event lies in every later deterministic history. Dominated convergence at nearby times preserves the original expectation identities.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.locally_bounded_right_continuous_martingale_in_right_filtration
    {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (F : Filtration ℝ≥0 m) (M : ℝ≥0 → Ω → ℝ) (hM : Martingale M F P)
    (hR : ∀ᵐ w ∂P, ∀ t : ℝ≥0, ContinuousWithinAt (fun s => M s w) (Ici t) t)
    (hEnv : ∀ T : ℝ≥0, ∃ U : Ω → ℝ, Integrable U P ∧
      ∀ᵐ w ∂P, ∀ t : ℝ≥0, t ≤ T → ‖M t w‖ ≤ U w) :
    Martingale M F.rightCont P := by sorry
