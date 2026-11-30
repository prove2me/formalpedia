-- Prove2me | Theorems.hex_c8.hex_48.Thm_FoundationsML_MultiClass_mdeepboost_sum_projected_exp_step
-- name    : FoundationsML.MultiClass.mdeepboost_sum_projected_exp_step
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:36:41.696135+00:00
-- url     : https://prove2.me/theorems/c8483c13-9fa2-540d-ab21-16e80944b221
-- title:
--   MDeepBoostSum projected step size (Figure 1, lines 6–8) minimizes $F_{\rm sum}$ along $e_k$ over $\alpha_k+\eta\ge0$
-- statement:
--   This theorem verifies the closed-form step size of the MDeepBoostSum algorithm (Kuznetsov, Mohri and Syed, *Multi-Class Deep Boosting*, NIPS 2014, Section 3.3, Figure 1, lines 6–8) for the exponential loss. It is the exact minimizer of the objective along the selected coordinate, subject to the nonnegativity constraint of projected coordinate descent.
--
--   **Setting.** Let $S=((x_1,y_1),\dots,(x_m,y_m))$, $m\ge1$, be a sample with labels in a finite set $\mathcal Y$ of at least two classes. Let $h_1,\dots,h_N:\mathcal X\times\mathcal Y\to\mathbb R$ and $\Lambda\in\mathbb R^N$. Write $h_j(x_i,y_i,y)=h_j(x_i,y_i)-h_j(x_i,y)$, $f_\alpha(x_i,y_i,y)=\sum_j\alpha_jh_j(x_i,y_i,y)$, and
--   $$
--   F_{\rm sum}(\alpha)=\frac1m\sum_{i=1}^m\sum_{y\ne y_i}e^{1-f_\alpha(x_i,y_i,y)}+\sum_j\Lambda_j\alpha_j .
--   $$
--   At the current point $\alpha$ and coordinate $k$, let
--   $$
--   S=\sum_{i}\sum_{y\ne y_i}e^{1-f_\alpha(x_i,y_i,y)},\qquad D(i,y)=\frac{e^{1-f_\alpha(x_i,y_i,y)}}{S},\qquad \epsilon=\frac12\Big(1-\mathbb E_{(i,y)\sim D}[h_k(x_i,y_i,y)]\Big).
--   $$
--   Assume $h_k(x_i,y_i,y)\in\{-1,+1\}$ for all $y\ne y_i$, and $0<\epsilon<1$.
--
--   **Statement.** Define the step
--   $$
--   \eta_t=\begin{cases}-\alpha_k,&\text{if }(1-\epsilon)e^{\alpha_k}-\epsilon e^{-\alpha_k}<\dfrac{\Lambda_km}{S},\\[2mm]
--   \log\Big[-\dfrac{\Lambda_km}{2\epsilon S}+\sqrt{\Big(\dfrac{\Lambda_km}{2\epsilon S}\Big)^2+\dfrac{1-\epsilon}{\epsilon}}\Big],&\text{otherwise.}\end{cases}
--   $$
--   Then $\alpha_k+\eta_t\ge0$, and
--   $$F_{\rm sum}(\alpha+\eta_te_k)\le F_{\rm sum}(\alpha+\eta'e_k)\qquad\text{for every }\eta'\text{ with }\alpha_k+\eta'\ge0.$$
--
--   So lines 6–8 of Figure 1 compute exactly $\eta_t=\operatorname{argmin}_{\alpha+\eta e_k\ge0}F_{\rm sum}(\alpha+\eta e_k)$, the step that defines projected coordinate descent in Section 3.3.
--
--   **Formalization Note.** Only the $k$-th coordinate of the constraint $\alpha+\eta e_k\ge0$ depends on $\eta$, so the constraint is stated as $-\alpha_k\le\eta$. The case of $\pm1$-valued differences is the one in which the closed form is an exact line search.
-- source:
--   Kuznetsov, Mohri, Syed, Multi-Class Deep Boosting, NIPS 2014 (https://papers.nips.cc/paper/5514-multi-class-deep-boosting), Section 3.3, projected coordinate descent (eta = argmin over alpha_{t-1}+eta e_k >= 0) and Figure 1 (MDeepBoostSum), lines 6-8, exponential loss

import Mathlib

namespace FoundationsML.MultiClass

open Finset in
theorem mdeepboost_sum_projected_exp_step {X L : Type*} [Fintype L] [DecidableEq L] [Nontrivial L] {m N : ℕ}
    (x : Fin m → X) (y : Fin m → L) (h : Fin N → X → L → ℝ) (Λ : Fin N → ℝ)
    (α : Fin N → ℝ) (k : Fin N) (hm : 0 < m)
    (hpm : ∀ i, ∀ l ∈ univ.erase (y i), h k (x i) (y i) - h k (x i) l = 1 ∨
      h k (x i) (y i) - h k (x i) l = -1) :
    let g : (Fin N → ℝ) → Fin m → L → ℝ := fun α i l => ∑ j, α j * (h j (x i) (y i) - h j (x i) l)
    let Fsum : (Fin N → ℝ) → ℝ := fun α => (1 / m) * (∑ i,
      ∑ l ∈ univ.erase (y i), Real.exp (1 - g α i l)) + ∑ j, Λ j * α j
    let S : ℝ := ∑ i, ∑ l ∈ univ.erase (y i), Real.exp (1 - g α i l)
    let D : Fin m → L → ℝ := fun i l => Real.exp (1 - g α i l) / S
    let ε : ℝ := (1 / 2) * (1 - ∑ i, ∑ l ∈ univ.erase (y i), D i l * (h k (x i) (y i) - h k (x i) l))
    0 < ε → ε < 1 →
    let ηt : ℝ := if (1 - ε) * Real.exp (α k) - ε * Real.exp (-α k) < Λ k * m / S then -α k
      else Real.log (-(Λ k * m / (2 * ε * S)) + Real.sqrt ((Λ k * m / (2 * ε * S)) ^ 2 + (1 - ε) / ε))
    (-α k ≤ ηt ∧
      ∀ η' : ℝ, -α k ≤ η' → Fsum (α + ηt • Pi.single k 1) ≤ Fsum (α + η' • Pi.single k 1)) := by sorry

end FoundationsML.MultiClass
