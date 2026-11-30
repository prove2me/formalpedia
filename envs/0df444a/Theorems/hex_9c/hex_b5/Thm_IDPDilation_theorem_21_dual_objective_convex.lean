-- Prove2me | Theorems.hex_9c.hex_b5.Thm_IDPDilation_theorem_21_dual_objective_convex
-- name    : IDPDilation.theorem_21_dual_objective_convex
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:20:44.408976+00:00
-- url     : https://prove2.me/theorems/9cb531d5-e1e5-593c-8701-55b671199198
-- title:
--   The dual surrogate objective $g$ of (27) is finite and convex (proof of Lig26 Theorem 21)
-- statement:
--   Let $v:\mathbb R^k\to\mathbb R^N$ be an affine map $v(y)=v_0+Ly$ with $v_0\in\mathbb R^N$ and $L\in\mathbb R^{N\times k}$; in [Lig26] this is $v(y)=[b_R;y;u_R]$. Let $Z_1,Z_2\subseteq\mathbb R^N$ be nonempty bounded sets; in [Lig26] these are $Z_1=\{z\in P:\|z\|_\infty\le\alpha\}$ and $Z_2=\{z\in\operatorname{rec}(P):\|z\|_\infty\le1\}$ for the dual polyhedron $P$. Let $\beta\ge0$ and
--
--   $$g(y)=\max\Big\{\sup_{z\in Z_1}v(y)^\top z,\ \ \beta\cdot\sup_{z\in Z_2}v(y)^\top z\Big\}\qquad(27).$$
--
--   Then:
--
--   1. both suprema are finite for every $y\in\mathbb R^k$, so $g$ is a finite real-valued function;
--   2. $g$ is convex on $\mathbb R^k$.
--
--   In the proof of Theorem 21 of [Lig26], $g$ replaces the possibly infinite LP value function $g'$ of (26) as the objective on the global variables $y$. Finiteness and convexity are exactly what Lemma 18 requires of the global objective.
--
--   **Formalization Note** The suprema are `sSup` of the images in $\mathbb R$ (finite since the images are bounded above and nonempty). $v(y)^\top z$ is `(v0 + L.mulVec y) ⬝ᵥ z`, and boundedness is `Bornology.IsBounded`.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, Appendix C, p. 39, proof of Theorem 21: 'A dual linear program of (26) is max{v(y)^⊤ z | z ∈ P} for v(y) = [b_R; y; u_R] … Set g(y) = max{ max{v(y)^⊤ z | ‖z‖∞ ≤ α, z ∈ P}, β · max{v(y)^⊤ z | ‖z‖∞ ≤ 1, z ∈ rec(P)} } (27) for some sufficiently large β > 0 … Note that g is finite.' (Convexity of g is required for g to serve as the convex global objective in Lemma 18.)

import Mathlib

namespace IDPDilation

theorem theorem_21_dual_objective_convex {N k : ℕ} (v0 : Fin N → ℝ)
    (L : Matrix (Fin N) (Fin k) ℝ) (Z1 Z2 : Set (Fin N → ℝ)) (h1 : Z1.Nonempty)
    (h1b : Bornology.IsBounded Z1) (h2 : Z2.Nonempty) (h2b : Bornology.IsBounded Z2)
    (β : ℝ) (hβ : 0 ≤ β) :
    (∀ y : Fin k → ℝ, BddAbove ((fun z => (v0 + L.mulVec y) ⬝ᵥ z) '' Z1) ∧
      BddAbove ((fun z => (v0 + L.mulVec y) ⬝ᵥ z) '' Z2)) ∧
    ConvexOn ℝ Set.univ (fun y : Fin k → ℝ =>
      max (sSup ((fun z => (v0 + L.mulVec y) ⬝ᵥ z) '' Z1))
        (β * sSup ((fun z => (v0 + L.mulVec y) ⬝ᵥ z) '' Z2))) := by sorry

end IDPDilation
