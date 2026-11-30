-- Prove2me | Theorems.hex_bb.hex_2b.Thm_FoundationsML_ModelSelection_polynomial_feature_linear_functions_dense
-- name    : FoundationsML.ModelSelection.polynomial_feature_linear_functions_dense
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:39:09.43358+00:00
-- url     : https://prove2.me/theorems/bb2b2d0d-66c3-5787-bbc0-adbe87c8711b
-- title:
--   Linear functions of monomial features $w\cdot\Phi(x)$ are dense in $C([a,b])$
-- statement:
--   For the monomial feature map, the regularization family $H=\bigcup_{\gamma>0}H_\gamma$ is dense in the continuous functions (Section 4.6).
--
--   Section 4.6 considers $H_\gamma=\{x\mapsto w\cdot\Phi(x):\|w\|\le\gamma\}$ and $H=\bigcup_{\gamma>0}H_\gamma$, the set of all linear functions of the features $\Phi(x)$. It states that "for some choices of $\Phi$ and the high-dimensional space, it can be shown that $H$ is indeed dense in the space of continuous functions over $\mathcal X$".
--
--   Take $\mathcal X=[a,b]\subset\mathbb R$ and the monomial features $\Phi(x)=(1,x,x^2,\dots)$ with finitely supported weight vectors $w$. Then for every continuous $f:[a,b]\to\mathbb R$ and every $\varepsilon>0$ there are $N\in\mathbb N$ and $w_0,\dots,w_{N-1}\in\mathbb R$ such that
--   $$\sup_{x\in[a,b]}\Big|f(x)-\sum_{i=0}^{N-1}w_i\,x^i\Big|<\varepsilon.$$
--
--   Every such hypothesis $x\mapsto w\cdot\Phi(x)$ belongs to $H_\gamma$ for $\gamma=\|w\|$, so $H$ is dense in $C([a,b])$ for the uniform norm. Hence the approximation error of $H$ can be made arbitrarily small, which is what motivates choosing such a rich $H$ and controlling complexity through $\gamma$, or equivalently through the regularization term.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.6 Regularization-based algorithms, density of H = union of H_gamma = {x -> w.Phi(x): ||w|| <= gamma} in the continuous functions (p. 72)

import Mathlib

open Set

namespace FoundationsML.ModelSelection

/-- Density of `H = ⋃_γ H_γ` for polynomial features (Mohri, Rostamizadeh & Talwalkar,
*Foundations of Machine Learning*, 2nd ed., 2018, Section 4.6, p. 72): with the monomial feature map
`Φ(x) = (1, x, x², …)` on a compact interval `[a, b]`, the linear hypotheses `x ↦ w · Φ(x)`
(finitely supported `w`) are uniformly dense in the continuous functions on `[a, b]`. -/
theorem polynomial_feature_linear_functions_dense (a b : ℝ) (f : ℝ → ℝ) (hf : ContinuousOn f (Icc a b)) (ε : ℝ) (hε : 0 < ε) :
    ∃ (N : ℕ) (w : Fin N → ℝ), ∀ x ∈ Icc a b, |f x - ∑ i : Fin N, w i * x ^ (i : ℕ)| < ε := by sorry

end FoundationsML.ModelSelection
