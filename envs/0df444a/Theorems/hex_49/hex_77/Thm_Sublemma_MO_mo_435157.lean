-- Prove2me | Theorems.hex_49.hex_77.Thm_Sublemma_MO_mo_435157
-- name    : Sublemma.MO.mo_435157
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T19:15:45.121829+00:00
-- url     : https://prove2.me/theorems/497783b9-5f5e-5c3d-9d7c-2370c1749f54
-- title:
--   A compact geodesic space with a Lipschitz selection that fails injectivity
-- statement:
--   There exists a compact metric space $X$ in which every pair of points is joined by a constant-speed geodesic and which admits a $1$-Lipschitz map from its nonempty compact subsets, with the Hausdorff metric, to $X$ sending $\{x\}$ to $x$. Yet some $1$-Lipschitz map from a subset of a metric space to $X$ has no $1$-Lipschitz extension to the whole space. The formulation allows $X$ to be empty.
-- source:
--   https://mathoverflow.net/questions/435157

import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Topology.MetricSpace.Lipschitz

set_option autoImplicit false
open TopologicalSpace

namespace Sublemma.MO
theorem mo_435157 :
  let nice (X : Type) [MetricSpace X] : Prop :=
    ∃ p : NonemptyCompacts X → X, LipschitzWith 1 p ∧
      ∀ (x : X) (A : NonemptyCompacts X), (A : Set X) = {x} → p A = x
  let geodesic (X : Type) [MetricSpace X] : Prop :=
    ∀ x y : X, ∃ γ : Set.Icc (0 : ℝ) 1 → X,
      γ ⟨0, le_rfl, zero_le_one⟩ = x ∧ γ ⟨1, zero_le_one, le_rfl⟩ = y ∧
      ∀ s t, dist (γ s) (γ t) = |(s : ℝ) - (t : ℝ)| * dist x y
  let metricInjective (X : Type) [MetricSpace X] : Prop :=
    ∀ (Y : Type) [MetricSpace Y] (S : Set Y) (f : S → X), LipschitzWith 1 f →
      ∃ g : Y → X, LipschitzWith 1 g ∧ ∀ a : S, g a.val = f a
  ∃ (X : Type) (m : MetricSpace X),
    letI : MetricSpace X := m
    nice X ∧ CompactSpace X ∧ geodesic X ∧ ¬ metricInjective X := by sorry
end Sublemma.MO
