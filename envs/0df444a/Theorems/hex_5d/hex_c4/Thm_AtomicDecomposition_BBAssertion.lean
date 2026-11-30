-- Prove2me | Theorems.hex_5d.hex_c4.Thm_AtomicDecomposition_BBAssertion
-- name    : AtomicDecomposition.BBAssertion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T13:55:42.285336+00:00
-- url     : https://prove2.me/theorems/5dc4230d-1d74-5bfa-972b-f8e0221a5c8d
-- title:
--   Atomic Decomposition: BBAssertion
-- statement:
--   The Atomic Decomposition construction uses the BBAssertion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Inspectordaniel/metric-surgery-lean/blob/91c2fc65884c9b284fdc6ba4071aa63c12ded471/Solution.lean#L125-L148
-- source:
--   https://github.com/Inspectordaniel/metric-surgery-lean/blob/91c2fc65884c9b284fdc6ba4071aa63c12ded471/Solution.lean#L125-L148

import Definitions.hex_4c.hex_5f.Def_Tablet_ApproximationMetric
import Definitions.hex_e2.hex_88.Def_Tablet_BBAssertion
import Definitions.hex_44.hex_6e.Def_Tablet_SurgeryEta
import Definitions.hex_ab.hex_22.Def_Tablet_C1SmallBall
import Definitions.hex_73.hex_8c.Def_Tablet_EtaRepeats
import Definitions.hex_0f.hex_88.Def_MetricSurgery_Solution
import Theorems.hex_95.hex_f3.Thm_ApproximationMetric
import Theorems.hex_92.hex_08.Thm_BBAssertion
import Theorems.hex_8e.hex_9e.Thm_C1SmallBall
import Theorems.hex_31.hex_b1.Thm_EtaRepeats
import Theorems.hex_91.hex_07.Thm_SurgeryEta

set_option autoImplicit false
open Set Filter Finset MeasureTheory ENNReal
open AtomicDecomposition

theorem AtomicDecomposition.BBAssertion {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [CompleteSpace E] [TopologicalSpace.SeparableSpace E] [Nonempty E]
    (hAK : MassSupFormulaStatement E) (hPS : PaoliniStepanovExistsStatement E)
    (GP : GeodesicPairing E)
    (T : MetricCurrent1 E) (hT0 : T.toFun ≠ 0) (hbdry : BoundaryZero T.toFun) :
    ∃ (n : ℕ → ℕ) (ghat : ℕ → ℕ → Curve E),
      (∀ l : ℕ, 0 < n l) ∧ Tendsto n atTop atTop ∧
      (∀ l : ℕ, 1 ≤ l → ∀ i < n l, IsClosedCurve (ghat l i)) ∧
      (∀ l : ℕ, 1 ≤ l → ∀ i < n l, IsPiecewiseGeodesic (ghat l i)) ∧
      (∀ l : ℕ, 1 ≤ l → ∀ i < n l,
        massOfFunctional (curveCurrent (ghat l i)) ≤ ENNReal.ofReal (ghat l i).len) ∧
      (∀ l : ℕ, 1 ≤ l → ∀ i < n l, (ghat l i).len ≤ 2 * (l : ℝ)) ∧
      (∀ ω : Form1 E, Tendsto (fun l : ℕ =>
          (massOfFunctional T.toFun).toReal / ((n l : ℝ) * l) *
            ∑ i ∈ Finset.range (n l), curveCurrent (ghat l i) ω)
          atTop (nhds (T.toFun ω))) ∧
      (Tendsto (fun l : ℕ => (1 / ((n l : ℝ) * l)) *
          ∑ i ∈ Finset.range (n l), (massOfFunctional (curveCurrent (ghat l i))).toReal)
        atTop (nhds 1)) ∧
      (Tendsto (fun l : ℕ => (1 / ((n l : ℝ) * l)) *
          ∑ i ∈ Finset.range (n l), (ghat l i).len)
        atTop (nhds 1))
    := by sorry
