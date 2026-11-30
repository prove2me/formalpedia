-- Prove2me | Theorems.hex_67.hex_ca.Thm_FoundationsML_MultiClass_deep_boosting_fsum_fmaxsum_convex_and_maxsum_derivative
-- name    : FoundationsML.MultiClass.deep_boosting_fsum_fmaxsum_convex_and_maxsum_derivative
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:04:05.370425+00:00
-- url     : https://prove2.me/theorems/67ca9171-8bc4-5d5b-94c9-dec8b2267fb1
-- title:
--   $F_{\rm sum}$ and $F_{\rm maxsum}$ are convex; coordinate derivative of $F_{\rm maxsum}$ (Kuznetsov–Mohri–Syed, Sec. 3.2–3.3)
-- statement:
--   This theorem makes precise two properties that Kuznetsov, Mohri and Syed (*Multi-Class Deep Boosting*, NIPS 2014, Section 3.2) state for the alternative objectives $F_{\rm sum}$ and $F_{\rm maxsum}$: they are convex and inherit the differentiability of the loss $\Phi$.
--
--   **Setting.** Let $S=((x_1,y_1),\dots,(x_m,y_m))$ be a sample with labels in a finite set $\mathcal Y$ of at least two classes, let $h_1,\dots,h_N:\mathcal X\times\mathcal Y\to\mathbb R$, and let $\Lambda\in\mathbb R^N$. Write $h_j(x_i,y_i,y)=h_j(x_i,y_i)-h_j(x_i,y)$. Let $\rho_{h_j}(x_i,y_i)=\min_{y\ne y_i}h_j(x_i,y_i,y)$ be the margin of $h_j$, which does not depend on $\alpha$. Put
--   $$
--   \begin{aligned}
--   F_{\rm sum}(\alpha)&=\frac1m\sum_{i=1}^m\sum_{y\ne y_i}\Phi\Big(1-\sum_j\alpha_jh_j(x_i,y_i,y)\Big)+\sum_j\Lambda_j\alpha_j,\\
--   F_{\rm maxsum}(\alpha)&=\frac1m\sum_{i=1}^m\Phi\Big(1-\sum_j\alpha_j\rho_{h_j}(x_i,y_i)\Big)+\sum_j\Lambda_j\alpha_j .
--   \end{aligned}
--   $$
--
--   **Statement.**
--
--   1. If $\Phi$ is convex on $\mathbb R$, then $F_{\rm sum}$ and $F_{\rm maxsum}$ are convex on $\mathbb R^N$.
--   2. If $\Phi$ is differentiable with derivative $\Phi'$, then for every $\alpha\in\mathbb R^N$ and every coordinate $k$, the directional derivative of $F_{\rm maxsum}$ along the unit vector $e_k$ is
--   $$
--   F_{\rm maxsum}'(\alpha,e_k)=-\frac1m\sum_{i=1}^m\Phi'\Big(1-\sum_j\alpha_j\rho_{h_j}(x_i,y_i)\Big)\,\rho_{h_k}(x_i,y_i)+\Lambda_k .
--   $$
--
--   Convexity guarantees that the coordinate-descent algorithms MDeepBoostSum and MDeepBoostMaxSum minimize a convex objective. The derivative formula shows that MDeepBoostMaxSum needs only the precomputed margins $\rho_{h_j}(x_i,y_i)$, with no sum over the classes.
--
--   **Formalization Note.** The derivative is stated as `HasDerivAt` of $\eta\mapsto F_{\rm maxsum}(\alpha+\eta e_k)$ at $\eta=0$. The minimum over $y\ne y_i$ is `Finset.inf'` over $\mathcal Y\setminus\{y_i\}$.
-- source:
--   Kuznetsov, Mohri, Syed, Multi-Class Deep Boosting, NIPS 2014 (https://papers.nips.cc/paper/5514-multi-class-deep-boosting), Section 3.2 ('Clearly, function Fsum is convex and inherits the differentiability properties of Phi'; 'As with Fsum, function Fmaxsum is convex and admits the same differentiability properties as Phi'; the rho_{h_j}(x_i,y_i) can be pre-computed) and Section 3.3 (directional derivative F'(alpha, e_k) used by MDeepBoostMaxSum), Eqs. (7)-(8)

import Mathlib

namespace FoundationsML.MultiClass

open Finset in
theorem deep_boosting_fsum_fmaxsum_convex_and_maxsum_derivative {X L : Type*} [Fintype L] [DecidableEq L] [Nontrivial L] {m N : ℕ}
    (x : Fin m → X) (y : Fin m → L) (h : Fin N → X → L → ℝ) (Λ : Fin N → ℝ) (Φ : ℝ → ℝ) :
    let g : (Fin N → ℝ) → Fin m → L → ℝ := fun α i l => ∑ j, α j * (h j (x i) (y i) - h j (x i) l)
    let ρh : Fin N → Fin m → ℝ := fun j i =>
      (univ.erase (y i)).inf' univ_nontrivial.erase_nonempty (fun l => h j (x i) (y i) - h j (x i) l)
    let Fsum : (Fin N → ℝ) → ℝ := fun α => (1 / m) * (∑ i,
      ∑ l ∈ univ.erase (y i), Φ (1 - g α i l)) + ∑ j, Λ j * α j
    let Fmaxsum : (Fin N → ℝ) → ℝ := fun α => (1 / m) * (∑ i,
      Φ (1 - ∑ j, α j * ρh j i)) + ∑ j, Λ j * α j
    (ConvexOn ℝ Set.univ Φ → ConvexOn ℝ Set.univ Fsum ∧ ConvexOn ℝ Set.univ Fmaxsum) ∧
    (∀ Φ' : ℝ → ℝ, (∀ u, HasDerivAt Φ (Φ' u) u) → ∀ (α : Fin N → ℝ) (k : Fin N),
      HasDerivAt (fun η : ℝ => Fmaxsum (α + η • Pi.single k 1))
        (-(1 / m) * (∑ i, Φ' (1 - ∑ j, α j * ρh j i) * ρh k i) + Λ k) 0) := by sorry

end FoundationsML.MultiClass
