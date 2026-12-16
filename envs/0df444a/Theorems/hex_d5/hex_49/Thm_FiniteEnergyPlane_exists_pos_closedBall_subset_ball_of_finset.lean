-- Prove2me | Theorems.hex_d5.hex_49.Thm_FiniteEnergyPlane_exists_pos_closedBall_subset_ball_of_finset
-- name    : FiniteEnergyPlane.exists_pos_closedBall_subset_ball_of_finset
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-15T23:20:54.342654+00:00
-- url     : https://prove2.me/theorems/d549f637-2146-58bb-810f-ab18a4093890
-- title:
--   A common separating radius for finitely many points of the unit disk
-- statement:
--   Let $\Gamma_0$ be a finite subset of the open unit disk $\mathbb{D}\subset\mathbb{C}$. There is $r>0$ such that for every $z'\in\Gamma_0$ the closed disk $\bar B(z',r)$ lies in $\mathbb{D}$, and $|z'-z''|\ge r$ for all $z''\in\Gamma_0$ with $z''\ne z'$.
--
--   This gives a common radius of disjoint, interior coordinate disks around the punctures of a punctured disk.
--
--   **Formalization Note** $\Gamma_0$ is a `Finset ℂ` contained in `ball 0 1`.
-- source:
--   Elementary; used for H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectisations III (1999), Section 11

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open Metric Filter Topology Set

/-- A finite set of points of the open unit disk admits a common radius `r > 0` such that the closed
disk of radius `r` about each point lies in the open unit disk and contains no other point of the
set. -/
theorem exists_pos_closedBall_subset_ball_of_finset (Γ₀ : Finset ℂ)
    (h : (Γ₀ : Set ℂ) ⊆ ball 0 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ z' ∈ Γ₀, closedBall z' r ⊆ ball 0 1 ∧
      ∀ z'' ∈ Γ₀, z'' ≠ z' → r ≤ dist z' z'' := by
  sorry

end FiniteEnergyPlane
