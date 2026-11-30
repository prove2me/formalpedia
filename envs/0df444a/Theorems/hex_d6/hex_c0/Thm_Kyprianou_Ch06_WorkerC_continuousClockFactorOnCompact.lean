-- Prove2me | Theorems.hex_d6.hex_c0.Thm_Kyprianou_Ch06_WorkerC_continuousClockFactorOnCompact
-- name    : Kyprianou.Ch06.WorkerC.continuousClockFactorOnCompact
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T15:49:33.810392+00:00
-- url     : https://prove2.me/theorems/d6c0daca-ee3f-507e-94c3-30018795d2ee
-- title:
--   Continuous plateau-invariant occupation factors continuously through a monotone clock
-- statement:
--   On a compact physical-time interval, two continuous nondecreasing functions L and A, with A constant on each level set of L, admit a continuous nondecreasing factor G on the clock-value interval such that A=G composed with L.
-- source:
--   Kyprianou (2006), Theorem 6.8 and Corollary 6.11, occupation in clock coordinates.

import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Instances.NNReal.Lemmas
open Set Function Topology
open scoped NNReal
set_option autoImplicit false

/-- Continuous monotone occupation descends continuously to the clock's
level interval when it is constant on every clock plateau. -/

theorem Kyprianou.Ch06.WorkerC.continuousClockFactorOnCompact (L A : NNReal → NNReal)
    (hLc : Continuous L) (hLm : Monotone L)
    (hAc : Continuous A) (hAm : Monotone A)
    (hplateau : ∀ s t, L s = L t → A s = A t) (T : NNReal) :
    let D := Icc (0 : NNReal) T
    let E := Icc (L 0) (L T)
    let f : D → E := fun t => ⟨L t, hLm t.2.1, hLm t.2.2⟩
    ∃ G : E → NNReal, Continuous G ∧ Monotone G ∧
      ∀ t : D, G (f t) = A t := by
  sorry
