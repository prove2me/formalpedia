-- Prove2me | Theorems.hex_bc.hex_a6.Thm_SATotalCoeffLB_L15_quad_complex_ltc
-- name    : SATotalCoeffLB.L15.quad_complex_ltc
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:05:59.413285+00:00
-- url     : https://prove2.me/theorems/bca632b7-2053-5f67-8072-b32f94d5f03c
-- title:
--   Local testability of the code on a quadripartite left-right Cayley complex
-- statement:
--   Assume the setting of the dispute bound: $G$ finite group, $A$ nonempty finite, $\varphi:A\to G$, two-sided expansion parameter $\lambda\ge0$ for left and right multiplication, $C_0\subseteq\mathbb F_2^A$ of relative distance $\ge\delta_0>0$ with $C_0\otimes C_0$ $\kappa_0$-agreement testable, and suppose
--   $$\lambda< c:=\frac{\kappa_0}{8+\kappa_0}\,\delta_0 .$$
--   Let $\mathcal C$ be the set of $y:G\times A\times A\to\mathbb F_2$ whose local views $(a,b)\mapsto y(g,a,b)$ and $(a,b)\mapsto y(\varphi(a)^{-1}h\varphi(b)^{-1},a,b)$ lie in $C_0\otimes C_0$ for all $g,h\in G$. For every word $x:G\times A\times A\to\mathbb F_2$ let $\zeta(x)$ be the number of vertices $g$ of class $00$ plus the number of vertices $h$ of class $11$ whose local view of $x$ is not in $C_0\otimes C_0$. Then there is $y\in\mathcal C$ with
--
--   $$\#\{(g,a,b):x(g,a,b)\ne y(g,a,b)\}\ \le\ |A|^2(1+2|A|)^2\Big(1+\frac{1}{c-\lambda}\Big)\,\zeta(x).$$
--
--   So $\mathcal C$ is a locally testable code whose tester reads one local view ($|A|^2$ bits) at a random vertex of class $00$ or $11$; with $|A|$ fixed, the detection constant does not depend on $|G|$.
-- source:
--   Dinur–Evra–Livne–Lubotzky–Mozes, Locally testable codes with constant rate, distance, and locality, arXiv:2111.04808, Theorem 4.5 (local testability) with Algorithm 1 and Propositions 4.7–4.8, adapted to the quadripartite double cover (vertices G×{0,1}^2, squares G×A×A, tests at the vertex classes 00 and 11).

import Mathlib

namespace SATotalCoeffLB.L15

theorem quad_complex_ltc {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (φ : A → G) (lam : ℝ) (hlam : 0 ≤ lam)
    (hL : ∀ u v : G → ℝ, ∑ g, u g = 0 → ∑ g, v g = 0 →
      |∑ g, ∑ a, u g * v (φ a * g)| ≤
        lam * Fintype.card A * √(∑ g, u g ^ 2) * √(∑ g, v g ^ 2))
    (hR : ∀ u v : G → ℝ, ∑ g, u g = 0 → ∑ g, v g = 0 →
      |∑ g, ∑ a, u g * v (g * φ a)| ≤
        lam * Fintype.card A * √(∑ g, u g ^ 2) * √(∑ g, v g ^ 2))
    (C₀ : Submodule (ZMod 2) (A → ZMod 2)) [DecidablePred (· ∈ C₀)] (δ₀ κ₀ : ℝ) (hδ₀ : 0 < δ₀) (hκ₀ : 0 < κ₀)
    (hd : ∀ z ∈ C₀, z ≠ 0 →
      δ₀ * Fintype.card A ≤ ((Finset.univ.filter fun a => z a ≠ 0).card : ℝ))
    (hagr : ∀ w₁ w₂ : A → A → ZMod 2, (∀ a, w₁ a ∈ C₀) → (∀ b, (fun a => w₂ a b) ∈ C₀) →
      ∃ w : A → A → ZMod 2, (∀ a, w a ∈ C₀) ∧ (∀ b, (fun a => w a b) ∈ C₀) ∧
        κ₀ * Fintype.card A * (((Finset.univ.filter fun a => w₁ a ≠ w a).card : ℝ) +
          ((Finset.univ.filter fun b => (fun a => w₂ a b) ≠ (fun a => w a b)).card : ℝ)) ≤
        ((Finset.univ.filter fun p : A × A => w₁ p.1 p.2 ≠ w₂ p.1 p.2).card : ℝ))
    (hc : lam < κ₀ / (8 + κ₀) * δ₀)
    (x : G → A → A → ZMod 2) :
    ∃ y : G → A → A → ZMod 2,
      ((∀ g a, (fun b => y g a b) ∈ C₀) ∧ (∀ g b, (fun a => y g a b) ∈ C₀) ∧
        (∀ h a, (fun b => y ((φ a)⁻¹ * h * (φ b)⁻¹) a b) ∈ C₀) ∧
        (∀ h b, (fun a => y ((φ a)⁻¹ * h * (φ b)⁻¹) a b) ∈ C₀)) ∧
      ((Finset.univ.filter fun p : G × A × A => x p.1 p.2.1 p.2.2 ≠ y p.1 p.2.1 p.2.2).card : ℝ) ≤
        (Fintype.card A : ℝ) ^ 2 * (1 + 2 * Fintype.card A) ^ 2 *
            (1 + 1 / (κ₀ / (8 + κ₀) * δ₀ - lam)) *
          (((Finset.univ.filter fun g =>
              ¬ ((∀ a, (fun b => x g a b) ∈ C₀) ∧ ∀ b, (fun a => x g a b) ∈ C₀)).card : ℝ) +
            ((Finset.univ.filter fun h =>
              ¬ ((∀ a, (fun b => x ((φ a)⁻¹ * h * (φ b)⁻¹) a b) ∈ C₀) ∧
                  ∀ b, (fun a => x ((φ a)⁻¹ * h * (φ b)⁻¹) a b) ∈ C₀)).card : ℝ)) := by sorry

end SATotalCoeffLB.L15
