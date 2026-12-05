-- Prove2me | Theorems.hex_bd.hex_95.Thm_Kyprianou_Ch08_StageB_bvZeroReserveUniqueStoppedRuinJump
-- name    : Kyprianou.Ch08.StageB.bvZeroReserveUniqueStoppedRuinJump
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T11:57:03.733089+00:00
-- url     : https://prove2.me/theorems/bd95a80c-752b-52c3-81bf-a32a2743cb34
-- title:
--   A zero-reserve strict ruin contributes its unique stopped jump mark
-- statement:
--   Consider a real right-continuous reserve path starting at zero and having left limits. Suppose that the path departs strictly upwards immediately after any zero visit, as holds almost surely for a spectrally negative bounded-variation Lévy process with positive physical drift. At finite strict ruin its reserve is negative and its left reserve is nonnegative. The discounted exponentially weighted marked jump count, stopped at ruin and limited to jumps that leave the reserve strictly negative, consists of exactly the ruin reward if ruin occurs by the horizon, and otherwise vanishes.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.bvZeroReserveUniqueStoppedRuinJump (f L : ℝ≥0 → ℝ) (hf : Measurable f) (hL : Measurable L) (hf0 : f 0 = 0)
    (hRight : ∀ t, ContinuousWithinAt f (Ici t) t)
    (hLeft : ∀ t, 0 < t → Tendsto f (𝓝[<] t) (𝓝 (L t)))
    (hDeparture : ∀ s, f s = 0 → ∃ e : ℝ≥0, 0 < e ∧
      ∀ u : ℝ≥0, 0 < u → u < e → 0 < f (s + u))
    (q c : ℝ) (H : ℝ≥0) :
    let τ : WithTop ℝ≥0 := sInf {t | ∃ u : ℝ≥0,
      0 < u ∧ (u : WithTop ℝ≥0) = t ∧ f u < 0}
    let J : Measure (ℝ≥0 × ℝ) :=
      ((Measure.count.restrict {t : ℝ≥0 | 0 < t ∧ f t - L t ≠ 0}).map
        (fun t => (t, f t - L t)))
    (∀ r : ℝ≥0, τ = (r : WithTop ℝ≥0) → 0 < r ∧ f r < 0 ∧ 0 ≤ L r) ∧
    ((∫⁻ p, if p.1 ≤ H ∧ (p.1 : WithTop ℝ≥0) ≤ τ ∧ L p.1 + p.2 < 0
      then ENNReal.ofReal (Real.exp (-q * (p.1 : ℝ) + c * (L p.1 + p.2)))
      else 0 ∂J) =
      if τ ≤ (H : WithTop ℝ≥0) then
        ENNReal.ofReal (Real.exp (-q * ((τ.untopD 0 : ℝ≥0) : ℝ) + c * f (τ.untopD 0)))
      else 0) := by sorry
