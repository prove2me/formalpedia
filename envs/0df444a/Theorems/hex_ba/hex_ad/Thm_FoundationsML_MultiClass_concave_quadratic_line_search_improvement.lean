-- Prove2me | Theorems.hex_ba.hex_ad.Thm_FoundationsML_MultiClass_concave_quadratic_line_search_improvement
-- name    : FoundationsML.MultiClass.concave_quadratic_line_search_improvement
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:00:25.82078+00:00
-- url     : https://prove2.me/theorems/baad2932-2248-5a74-a905-f10c05a489fc
-- title:
--   Line-search gain for $\Theta(\alpha)=-\frac12\alpha^\top J\alpha+\langle h,\alpha\rangle$: $g^2/(2\eta^\top J\eta)$, and $\ge\frac12\min(D,g/q)g$ on $(0,D]$ (Tsochantaridis et al., Lemma 10)
-- statement:
--   This is the line-search improvement estimate for concave quadratic programs behind the iteration bound of the cutting-plane algorithm for structural SVMs (Tsochantaridis–Joachims–Hofmann–Altun, Lemma 10 and Corollaries 11–13).
--
--   Let $J\in\mathbb R^{m\times m}$ be symmetric positive semidefinite, $h\in\mathbb R^m$, and
--
--   $$
--   \Theta(\alpha)=-\tfrac12\,\alpha^\top J\alpha+\langle h,\alpha\rangle ,
--   $$
--
--   and assume that $\Theta$ is bounded above. Let $\alpha_o,\eta\in\mathbb R^m$ with $g:=\langle\nabla\Theta(\alpha_o),\eta\rangle=\langle h-J\alpha_o,\eta\rangle>0$, and put $q:=\eta^\top J\eta$. Then:
--
--   1. $\Theta(\alpha_o+\beta\eta)-\Theta(\alpha_o)=\beta\bigl(g-\tfrac\beta2q\bigr)$ for every $\beta\in\mathbb R$, and $q>0$;
--   2. (Lemma 10)
--   $$
--   \max_{\beta>0}\Theta(\alpha_o+\beta\eta)-\Theta(\alpha_o)=\frac{g^2}{2q},
--   $$
--   attained at $\beta^*=g/q$;
--   3. (Corollary 12) for every $D>0$,
--   $$
--   \max_{0<\beta\le D}\Theta(\alpha_o+\beta\eta)-\Theta(\alpha_o)=\begin{cases}\dfrac{g^2}{2q}&\text{if } g\le Dq,\\[2mm] Dg-\dfrac{D^2}{2}q&\text{otherwise,}\end{cases}
--   $$
--   and this maximum is at least $\tfrac12\min\{D,\,g/q\}\,g$;
--   4. (Corollaries 11 and 13) for a coordinate direction $\eta=e_r$, $g=\partial\Theta/\partial\alpha_r(\alpha_o)$ and $q=J_{rr}$. So the improvements are $\frac1{2J_{rr}}(\partial_r\Theta)^2$ and at least $\frac12\min\{D,\partial_r\Theta/J_{rr}\}\,\partial_r\Theta$.
--
--   In the cutting-plane algorithm, the dual of the structural SVM restricted to the current working set has this form. Adding a constraint violated by more than $\varepsilon$ gives a direction with $g\ge\varepsilon$. The lower bound in item 3 then shows that each iteration increases the dual by a fixed amount, which bounds the number of iterations.
--
--   **Formalization Note** Vectors are `Fin m → ℝ`; $J\alpha$ is `J *ᵥ α` and inner products are `⬝ᵥ`. Symmetry is $J^\top=J$ and positive semidefiniteness is $v^\top Jv\ge0$ for all $v$. The maxima are stated with `IsGreatest` over the sets of attainable gains. The source writes "upper bounded" in Corollary 12 for what is a lower bound.
-- source:
--   Tsochantaridis, Joachims, Hofmann and Altun, Large Margin Methods for Structured and Interdependent Output Variables, JMLR 6:1453-1484, 2005, https://www.jmlr.org/papers/volume6/tsochantaridis05a/tsochantaridis05a.pdf, Section 4.2, Lemma 10 and Corollaries 11-13, pp. 1465-1466

import Mathlib

namespace FoundationsML.MultiClass

open Matrix Finset

theorem concave_quadratic_line_search_improvement {m : ℕ} (J : Matrix (Fin m) (Fin m) ℝ) (hJs : Jᵀ = J)
    (hJ : ∀ v : Fin m → ℝ, 0 ≤ v ⬝ᵥ (J *ᵥ v)) (h α₀ η : Fin m → ℝ) :
    let Θ : (Fin m → ℝ) → ℝ := fun α => -(1 / 2) * (α ⬝ᵥ (J *ᵥ α)) + h ⬝ᵥ α
    -- the directional derivative `⟨∇Θ(α₀), η⟩` and the curvature `η'Jη`
    let g : ℝ := (h - J *ᵥ α₀) ⬝ᵥ η
    let q : ℝ := η ⬝ᵥ (J *ᵥ η)
    BddAbove (Set.range Θ) → 0 < g →
    -- the gain along the ray
    (∀ β : ℝ, Θ (α₀ + β • η) - Θ α₀ = β * (g - β / 2 * q)) ∧
    0 < q ∧
    -- Lemma 10
    IsGreatest {d | ∃ β : ℝ, 0 < β ∧ d = Θ (α₀ + β • η) - Θ α₀} (g ^ 2 / (2 * q)) ∧
    -- Corollary 12
    (∀ D : ℝ, 0 < D →
      IsGreatest {d | ∃ β : ℝ, 0 < β ∧ β ≤ D ∧ d = Θ (α₀ + β • η) - Θ α₀}
        (if g ≤ D * q then g ^ 2 / (2 * q) else D * g - D ^ 2 / 2 * q) ∧
      1 / 2 * min D (g / q) * g ≤ (if g ≤ D * q then g ^ 2 / (2 * q) else D * g - D ^ 2 / 2 * q)) ∧
    -- Corollaries 11 and 13: for a coordinate direction the quantities are a partial derivative
    -- and a diagonal entry
    (∀ r : Fin m, η = Pi.single r 1 → g = (h - J *ᵥ α₀) r ∧ q = J r r) := by sorry

end FoundationsML.MultiClass
