-- Prove2me | Theorems.hex_da.hex_24.Thm_FoundationsML_MultiClass_decoupled_loss_not_realizable_linear_consistent
-- name    : FoundationsML.MultiClass.decoupled_loss_not_realizable_linear_consistent
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T06:13:42.554494+00:00
-- url     : https://prove2.me/theorems/da248d6b-7a37-58bb-a722-a627e56aa9dc
-- title:
--   Decoupled losses $-h_y+\sum_z\ell(h_z)$ are not realizable $H$-consistent for linear $H$ (Long–Servedio, Theorem 10)
-- statement:
--   This is Theorem 10 of Long and Servedio (*Consistency versus Realizable H-Consistency for Multiclass Classification*, ICML 2013, Section 4). Decoupled multiclass losses of the form
--   $$
--   L_\ell(y,h_1(x),\dots,h_k(x))=-h_y(x)+\sum_{z=1}^k\ell(h_z(x))
--   $$
--   are not realizable $H$-consistent for the class $H$ of linear scoring functions $x\mapsto v\cdot x$. This holds even though many of them, such as $L_{\mathrm{logit}}$ with $\ell(x)=\ln(1+e^x)$ and $L_Q$ with $\ell(x)=x^2/2$, are consistent over all scoring functions (Zhang 2004, Section 4.4.2).
--
--   **Hypotheses on $\ell:\mathbb R\to\mathbb R$.**
--
--   1. $\ell(x)>0$ for all $x$;
--   2. $\ell$ is twice continuously differentiable;
--   3. $\ell$ is strictly convex;
--   4. $\ell(x)\to+\infty$ as $x\to+\infty$;
--   5. $\inf_x(\ell(x)-x)>-\infty$;
--   6. $\ell''(0)>0$.
--
--   **Statement.** With $k=8$ classes and domain $\mathbb R^2$, there are a source $P$ and an $\varepsilon>0$ with the following properties.
--
--   - $P$ is supported on eight labelled points $(x_s,s)$ with probabilities $p_s\ge0$, $\sum_sp_s=1$.
--   - $P$ is realizable with respect to linear scoring functions: there are $w_1,\dots,w_8$ with $w_z\cdot x_s<w_s\cdot x_s$ for every $z\neq s$.
--   - For every $\delta>0$ there is a linear scorer $V=(v_1,\dots,v_8)$ that $\delta$-minimizes the expected loss over all linear scorers,
--   $$
--   \Psi(V)=\sum_sp_s\Big(-v_s\cdot x_s+\sum_z\ell(v_z\cdot x_s)\Big)\le\Psi(U)+\delta\qquad\text{for all }U,
--   $$
--   and yet every classifier $g$ choosing an argmax of $(v_z\cdot x)_z$ errs with probability at least $\varepsilon$:
--   $$
--   \sum_{s:\,g(x_s)\neq s}p_s\ \ge\ \varepsilon .
--   $$
--
--   This is the negation of realizable $H$-consistency (Definition 6). The source is the paper's: the eight unit vectors $w_i=(\cos\frac{2\pi i}8,\sin\frac{2\pi i}8)$, with light points of mass $\alpha$ and heavy points of mass $\frac14-\alpha$. The witness is $\varepsilon=4\alpha$.
--
--   **Hypothesis 6 is needed by the paper's proof.** Equation (3) of the paper chooses $\tau$ with $1/\sqrt2\le\ell''(x)/\ell''(0)\le\sqrt2$ on $[-\tau,\tau]$, and sets $\alpha=\min\{\tau\ell''(0)/5,1/20\}$. Both require $\ell''(0)>0$, which strict convexity alone does not give (e.g. $\ell(x)=1+x^4$). Both $L_{\mathrm{logit}}$ and $L_Q$ satisfy it.
--
--   **Formalization Note.** Points are indexed by $s\in\{0,\dots,7\}$ (the paper's $i=s+1$), and point $s$ has label $s$. Their coordinates are written with $c=1/\sqrt2$. A scorer is an $8\times2$ real matrix. "$\delta$-minimizes" is stated as $\Psi(V)\le\Psi(U)+\delta$ for all $U$, which is equivalent to $|\Psi(V)-\inf\Psi|\le\delta$.
-- source:
--   Long & Servedio, Consistency versus Realizable H-Consistency for Multiclass Classification, ICML 2013, http://proceedings.mlr.press/v28/long13.pdf, Section 4, Theorem 10 and its proof (Eqs. (3)-(9)), Definition 6; extra hypothesis l''(0)>0 used implicitly in Eq. (3)

import Mathlib

namespace FoundationsML.MultiClass

open Finset Filter Topology

theorem decoupled_loss_not_realizable_linear_consistent (ℓ : ℝ → ℝ) (hpos : ∀ x, 0 < ℓ x) (hC2 : ContDiff ℝ 2 ℓ)
    (hsc : StrictConvexOn ℝ Set.univ ℓ) (htop : Tendsto ℓ atTop atTop)
    (hbdd : BddBelow (Set.range fun x => ℓ x - x)) (h0 : 0 < deriv (deriv ℓ) 0) :
    ∃ (x : Fin 8 → Fin 2 → ℝ) (p : Fin 8 → ℝ) (Wt : Fin 8 → Fin 2 → ℝ),
      (∀ s, 0 ≤ p s) ∧ ∑ s, p s = 1 ∧
      (∀ s z, z ≠ s → ∑ i, Wt z i * x s i < ∑ i, Wt s i * x s i) ∧
      ∃ ε > 0, ∀ δ > 0, ∃ V : Fin 8 → Fin 2 → ℝ,
        (∀ U : Fin 8 → Fin 2 → ℝ,
          ∑ s, p s * (-(∑ i, V s i * x s i) + ∑ z, ℓ (∑ i, V z i * x s i)) ≤
            ∑ s, p s * (-(∑ i, U s i * x s i) + ∑ z, ℓ (∑ i, U z i * x s i)) + δ) ∧
        ∀ g : Fin 8 → Fin 8, (∀ s z, ∑ i, V z i * x s i ≤ ∑ i, V (g s) i * x s i) →
          ε ≤ ∑ s, if g s = s then 0 else p s := by sorry

end FoundationsML.MultiClass
