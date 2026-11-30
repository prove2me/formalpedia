-- Prove2me | Theorems.hex_67.hex_45.Thm_FourBlockIP_Theorem2_box_encoding
-- name    : FourBlockIP.Theorem2.box_encoding
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:35:24.314451+00:00
-- url     : https://prove2.me/theorems/67453363-4f58-59ee-859f-1b4fdc10a6ab
-- title:
--   Encoding the global bounds $l_0\le y\le u_0$ as $Vy\le w$ with $2p$ rows and $\rho\le\|u_0-l_0\|_\infty$ (proof of Theorem 2)
-- statement:
--   Let $l_0,u_0\in\mathbb Z^p$ be the bounds on the global variables of a 4-block IP, and let $\rho\in\mathbb R$ satisfy $\rho\ge (u_0)_j-(l_0)_j$ for every coordinate $j$, i.e. $\rho\ge\|u_0-l_0\|_\infty$. Then there are an integer matrix $V$ with $2p$ rows (indexed by $[p]\sqcup[p]$) and $p$ columns and a vector $w\in\mathbb Z^{2p}$ such that:
--
--   1. the constraints $Vy\le w$ describe exactly the box of global bounds:
--   $$\{y\in\mathbb R^p : Vy\le w\}=\{y\in\mathbb R^p : l_0\le y\le u_0\};$$
--   2. this polyhedron lies in the ball of radius $\rho$ around $l_0$ in the $\ell_\infty$-norm: every $y$ with $Vy\le w$ satisfies $|y_j-(l_0)_j|\le\rho$ for all $j$.
--
--   In the proof of Theorem 2 this is how the 4-block instance is placed in the framework of Lemma 7 (and Lemma 6): the global bounds become the $\ell=2p$ constraints $Vy\le w$, and the radius parameter is $\rho\le\|u_0-l_0\|_\infty\le\|u-l\|_\infty$.
--
--   **Formalization Note** The $2p$ rows are indexed by `Fin p ⊕ Fin p`. The ball condition is stated coordinatewise with center $c=l_0$, matching the hypothesis format of `FourBlockIP.Lemma6.phase_ball`.
-- source:
--   M. Koutecký, A. Lassota, K. Ligthart, 4-Block Integer Programming is in FPT (mission source), Section 3, p. 9, proof of Theorem 2: 'We encode the global variable bounds l0 ≤ y ≤ u0 in V y ≤ w with ℓ = 2p constraints. … We can take ρ ≤ ‖u0 − l0‖∞ ≤ ‖u − l‖∞.' (ρ is the radius of a ball containing {y : V y ≤ w}, as required in Lemma 6 = Lemma 18 of [Lig26]).

import Mathlib

namespace FourBlockIP.Theorem2

theorem box_encoding {p : ℕ} (l0 u0 : Fin p → ℤ) (ρ : ℝ) (hρ : ∀ j, ((u0 j - l0 j : ℤ) : ℝ) ≤ ρ) :
    ∃ (V : Matrix (Fin p ⊕ Fin p) (Fin p) ℤ) (w : Fin p ⊕ Fin p → ℤ),
      (∀ y : Fin p → ℝ, (∀ i, ∑ j, (V i j : ℝ) * y j ≤ w i) ↔ ∀ j, (l0 j : ℝ) ≤ y j ∧ y j ≤ u0 j) ∧
      (∀ y : Fin p → ℝ, (∀ i, ∑ j, (V i j : ℝ) * y j ≤ w i) → ∀ j, |y j - l0 j| ≤ ρ) := by sorry

end FourBlockIP.Theorem2
