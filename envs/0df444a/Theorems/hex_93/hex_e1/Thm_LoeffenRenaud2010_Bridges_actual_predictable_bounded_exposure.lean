-- Prove2me | Theorems.hex_93.hex_e1.Thm_LoeffenRenaud2010_Bridges_actual_predictable_bounded_exposure
-- name    : LoeffenRenaud2010.Bridges.actual_predictable_bounded_exposure
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T13:27:42.402823+00:00
-- url     : https://prove2.me/theorems/93e14483-9157-5c0e-a0db-df95e65ef278
-- title:
--   The bounded surviving pre-reserve exposure is predictable
-- statement:
--   Evaluate an already predictable stopped jump kernel at a fixed mark that crosses the entire bounded reserve band.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Probability.Process.Stopping
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter ProbabilityTheory AvramDividend.Classical
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_predictable_bounded_exposure {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (x M : ℝ) (hM : 0 ≤ M) (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D) :
    let Z := fun p : ℝ≥0 × Ω => Function.leftLim (fun u => x+X.X u p.2-rightLimit D u p.2) p.1
    MeasurableSet[𝓕.rightCont.predictable]
      {p : ℝ≥0 × Ω | 0 < p.1 ∧ p.1 ≤ 1 ∧ (p.1 : ℝ≥0∞) ≤ ruinTime X x D p.2 ∧
        0 ≤ Z p ∧ Z p ≤ M} := by
  sorry
