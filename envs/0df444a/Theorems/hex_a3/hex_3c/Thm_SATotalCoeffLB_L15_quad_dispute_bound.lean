-- Prove2me | Theorems.hex_a3.hex_3c.Thm_SATotalCoeffLB_L15_quad_dispute_bound
-- name    : SATotalCoeffLB.L15.quad_dispute_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:05:59.901975+00:00
-- url     : https://prove2.me/theorems/a33c3568-d6ec-570b-8d01-e13e67c8d720
-- title:
--   Locally optimal local views on a quadripartite left-right Cayley complex have many disputes
-- statement:
--   Setting: $G$ a finite group, $A$ a nonempty finite index set, $\varphi:A\to G$, $\lambda\ge0$ with the two-sided bounds
--   $$\Big|\sum_g\sum_a u(g)v(\varphi(a)g)\Big|,\ \Big|\sum_g\sum_a u(g)v(g\varphi(a))\Big|\le\lambda|A|\,\|u\|_2\|v\|_2$$
--   for mean-zero $u,v$. $C_0\subseteq\mathbb F_2^A$ is a linear code with relative distance $\ge\delta_0>0$ such that $C_0\otimes C_0$ is $\kappa_0$-agreement testable ($\kappa_0>0$).
--
--   The quadripartite complex has vertices $(i,j,g)\in\{0,1\}^2\times G$; the $A$-edge $(j,g,a)$ joins $(0,j,g)$ to $(1,j,\varphi(a)g)$ and the $B$-edge $(i,g,b)$ joins $(i,0,g)$ to $(i,1,g\varphi(b))$. A collection $W$ assigns to each vertex a local codeword $W_{i,j,g}\in C_0\otimes C_0$ (an $A\times A$ matrix). An $A$-edge $(j,g,a)$ is a *dispute* if row $a$ of $W_{0,j,g}$ differs from row $a$ of $W_{1,j,\varphi(a)g}$; a $B$-edge $(i,g,b)$ is a dispute if column $b$ of $W_{i,0,g}$ differs from column $b$ of $W_{i,1,g\varphi(b)}$. Suppose $W$ is locally optimal: no vertex can replace its local codeword by another element of $C_0\otimes C_0$ and decrease the number of disputes at its incident edges. If at least one dispute exists, then
--
--   $$\#\{\text{disputes}\}\ \ge\ \Big(\frac{\kappa_0}{8+\kappa_0}\,\delta_0-\lambda\Big)|G| .$$
--
--   This is the heart of the local testability proof of Dinur–Evra–Livne–Lubotzky–Mozes: local distance and agreement testability force disputes to propagate along the parallel and the two-step walks, and expansion then forces a constant fraction of disputes.
-- source:
--   Dinur–Evra–Livne–Lubotzky–Mozes, Locally testable codes with constant rate, distance, and locality, arXiv:2111.04808, Proposition 4.8 with Claims 4.10, 4.11, 4.12, Lemma 4.13, Lemma 3.13 and Lemma 2.2, adapted to the quadripartite double cover (vertices G×{0,1}^2, squares G×A×A).

import Mathlib

namespace SATotalCoeffLB.L15

theorem quad_dispute_bound {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (φ : A → G) (lam : ℝ) (hlam : 0 ≤ lam)
    (hL : ∀ u v : G → ℝ, ∑ g, u g = 0 → ∑ g, v g = 0 →
      |∑ g, ∑ a, u g * v (φ a * g)| ≤
        lam * Fintype.card A * √(∑ g, u g ^ 2) * √(∑ g, v g ^ 2))
    (hR : ∀ u v : G → ℝ, ∑ g, u g = 0 → ∑ g, v g = 0 →
      |∑ g, ∑ a, u g * v (g * φ a)| ≤
        lam * Fintype.card A * √(∑ g, u g ^ 2) * √(∑ g, v g ^ 2))
    (C₀ : Submodule (ZMod 2) (A → ZMod 2)) (δ₀ κ₀ : ℝ) (hδ₀ : 0 < δ₀) (hκ₀ : 0 < κ₀)
    (hd : ∀ z ∈ C₀, z ≠ 0 →
      δ₀ * Fintype.card A ≤ ((Finset.univ.filter fun a => z a ≠ 0).card : ℝ))
    (hagr : ∀ w₁ w₂ : A → A → ZMod 2, (∀ a, w₁ a ∈ C₀) → (∀ b, (fun a => w₂ a b) ∈ C₀) →
      ∃ w : A → A → ZMod 2, (∀ a, w a ∈ C₀) ∧ (∀ b, (fun a => w a b) ∈ C₀) ∧
        κ₀ * Fintype.card A * (((Finset.univ.filter fun a => w₁ a ≠ w a).card : ℝ) +
          ((Finset.univ.filter fun b => (fun a => w₂ a b) ≠ (fun a => w a b)).card : ℝ)) ≤
        ((Finset.univ.filter fun p : A × A => w₁ p.1 p.2 ≠ w₂ p.1 p.2).card : ℝ))
    (W : Fin 2 → Fin 2 → G → A → A → ZMod 2)
    (hW : ∀ i j g, (∀ a, W i j g a ∈ C₀) ∧ ∀ b, (fun a => W i j g a b) ∈ C₀)
    (hopt : ∀ (i j : Fin 2) (g : G) (w : A → A → ZMod 2),
      (∀ a, w a ∈ C₀) → (∀ b, (fun a => w a b) ∈ C₀) →
      (Finset.univ.filter fun a =>
          W i j g a ≠ (if i = 0 then W 1 j (φ a * g) a else W 0 j ((φ a)⁻¹ * g) a)).card +
        (Finset.univ.filter fun b => (fun a => W i j g a b) ≠
          (if j = 0 then fun a => W i 1 (g * φ b) a b else fun a => W i 0 (g * (φ b)⁻¹) a b)).card ≤
      (Finset.univ.filter fun a =>
          w a ≠ (if i = 0 then W 1 j (φ a * g) a else W 0 j ((φ a)⁻¹ * g) a)).card +
        (Finset.univ.filter fun b => (fun a => w a b) ≠
          (if j = 0 then fun a => W i 1 (g * φ b) a b else fun a => W i 0 (g * (φ b)⁻¹) a b)).card)
    (hdisp : (∃ j g a, W 0 j g a ≠ W 1 j (φ a * g) a) ∨
      ∃ i g b, (fun a => W i 0 g a b) ≠ (fun a => W i 1 (g * φ b) a b)) :
    (κ₀ / (8 + κ₀) * δ₀ - lam) * Fintype.card G ≤
      ((Finset.univ.filter fun p : Fin 2 × G × A =>
          W 0 p.1 p.2.1 p.2.2 ≠ W 1 p.1 (φ p.2.2 * p.2.1) p.2.2).card : ℝ) +
      ((Finset.univ.filter fun p : Fin 2 × G × A =>
          (fun a => W p.1 0 p.2.1 a p.2.2) ≠ (fun a => W p.1 1 (p.2.1 * φ p.2.2) a p.2.2)).card : ℝ) := by
  sorry

end SATotalCoeffLB.L15
