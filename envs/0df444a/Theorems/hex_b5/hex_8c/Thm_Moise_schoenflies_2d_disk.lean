-- Prove2me | Theorems.hex_b5.hex_8c.Thm_Moise_schoenflies_2d_disk
-- name    : Moise.schoenflies_2d_disk
-- status  : Open
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T18:46:53.382556+00:00
-- url     : https://prove2.me/theorems/b58c8114-d032-5811-8735-074da372767d
-- title:
--   2D Schoenflies theorem (closed disk extension)
-- statement:
--   Let $\gamma : S^1 \to \mathbb{R}^2$ be a continuous injective map, and let $U \subset \mathbb{R}^2 \setminus \gamma(S^1)$ be its bounded open connected complementary component with frontier $\gamma(S^1)$. Then $\gamma$ extends to a homeomorphism $\varphi : \overline{B}(0,1) \to \overline{U}$.
-- source:
--   E. E. Moise, Geometric Topology in Dimensions 2 and 3, Springer GTM 47, 1977, Chapter 9, Theorem 6 (The Schönflies theorem, first form), pp. 68–69.

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Bornology.Basic

namespace Moise

theorem schoenflies_2d_disk
    (γ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2))
    (hγ : Continuous γ) (hinj : Function.Injective γ)
    (inside : Set (EuclideanSpace ℝ (Fin 2)))
    (hinside_open : IsOpen inside) (hinside_conn : IsConnected inside)
    (hinside_bdd : Bornology.IsBounded inside)
    (hinside_fr : frontier inside = Set.range γ)
    (hinside_sub : inside ⊆ (Set.range γ)ᶜ) :
    ∃ φ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ closure inside,
      ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (φ ⟨x.1, Metric.sphere_subset_closedBall x.2⟩ : EuclideanSpace ℝ (Fin 2)) = γ x := by sorry

end Moise
