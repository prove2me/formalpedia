-- Prove2me | Theorems.hex_7b.hex_c8.Thm_MindUpload_Boundary_exactReadoutWithOneBoundaryAggregate
-- name    : MindUpload.Boundary.exactReadoutWithOneBoundaryAggregate
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-05T20:31:46.300067+00:00
-- url     : https://prove2.me/theorems/7bc8e9e3-0144-58fd-bd0b-5ffaacc4de3d
-- title:
--   Exact readout uncertainty from missing boundary inputs under one measured aggregate
-- statement:
--   Two reconstructed circuits are compared on their common coverage, with external inputs not individually observed. Consider a finite linear surrogate for the effect of those inputs on a readout. Index the missing boundary inputs by a finite set $S$. The unknown deviations $z_i$ from a nominal boundary input satisfy $\sum_{i\in S} a_i z_i=0$, because one weighted aggregate is measured and fixed. Assume $\sum_i a_i^2>0$ and $\sum_i z_i^2\le E$ for an energy bound $E\ge0$. The readout shift is $\sum_i c_i z_i$. All sums are over $S$.
--
--   Write $\lambda=(\sum_i a_i c_i)/(\sum_i a_i^2)$ and $p_i=c_i-\lambda a_i$. Prove that a proposed shift $w$ is attainable by some compatible input if and only if
--   $$w^2\le E\sum_{i\in S}p_i^2.$$
--   The claim includes the degenerate case in which the readout is proportional to the measured aggregate and the only attainable shift is zero.
--
--   This finite sensitivity question is derived from condition C4 in the public research guide, which calls for specifying the treatment of inputs outside shared coverage. The result describes exactly what the aggregate and energy bound imply in a linear surrogate. It does not assert either assumption for an actual reconstructed circuit.
-- source:
--   https://mind-upload.com/action.html

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open scoped BigOperators

namespace MindUpload.Boundary

theorem exactReadoutWithOneBoundaryAggregate {I : Type*}
    (s : Finset I) (a c : I → ℝ) (E w : ℝ)
    (hA : 0 < ∑ i ∈ s, (a i)^2) (hE : 0 ≤ E) :
    let lambda := (∑ i ∈ s, a i * c i) / (∑ i ∈ s, (a i)^2)
    let p : I → ℝ := fun i => c i - lambda*a i
    let P := ∑ i ∈ s, (p i)^2
    (∃ z : I → ℝ,
      (∑ i ∈ s, a i*z i) = 0 ∧ (∑ i ∈ s, (z i)^2) ≤ E ∧
      (∑ i ∈ s, c i*z i) = w) ↔ w^2 ≤ P*E := by sorry

end MindUpload.Boundary
