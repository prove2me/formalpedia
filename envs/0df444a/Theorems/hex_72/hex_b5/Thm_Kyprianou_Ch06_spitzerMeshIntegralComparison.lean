-- Prove2me | Theorems.hex_72.hex_b5.Thm_Kyprianou_Ch06_spitzerMeshIntegralComparison
-- name    : Kyprianou.Ch06.spitzerMeshIntegralComparison
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T14:43:20.691136+00:00
-- url     : https://prove2.me/theorems/72b55251-2092-4e27-8807-df79e2914eec
-- title:
--   Mesh-average divergence and finiteness comparison
-- statement:
--   If geometrically sampled occupation sums diverge uniformly as the mesh shrinks then the continuous reciprocal-time integral diverges; if the sums are uniformly bounded then the integral is finite. Use exact mesh averaging, reciprocal-time kernel bounds and monotone convergence.
-- source:
--   Kyprianou (2006), Exercise 6.8, independent mesh-averaging proof

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Data.ENNReal.Real
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
open MeasureTheory Set Filter
open scoped ENNReal BigOperators
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem spitzerMeshIntegralComparison (f : Real → ENNReal) (hf : Measurable f) :
    let F (h : Real) := ∑' n : Nat, ENNReal.ofReal (1/(n+1:Real))*f ((n+1:Real)*h)
    let I := ∫⁻ t in Ioi (0:Real), ENNReal.ofReal (1/t)*f t ∂volume
    ((∀ M : ENNReal, M<⊤ → ∃ δ : Real, 0<δ ∧ ∀ h : Real, 0<h → h<δ → M≤F h) → I=⊤) ∧
    ((∃ C : ENNReal, C<⊤ ∧ ∃ δ : Real, 0<δ ∧ ∀ h : Real, 0<h → h<δ → F h≤C) → I<⊤) := by
  sorry
end Kyprianou.Ch06
