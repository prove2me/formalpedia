-- Prove2me | Theorems.hex_c0.hex_87.Thm_FoundationsML_MultiClass_weston_watkins_dual_weak_duality
-- name    : FoundationsML.MultiClass.weston_watkins_dual_weak_duality
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T07:16:55.164279+00:00
-- url     : https://prove2.me/theorems/c087c45d-ce63-5936-856c-6240e14dfd6d
-- title:
--   Weston–Watkins multi-class SVM: dual objective $2\sum\alpha-\frac12\sum_n\|\sum_i(c_i^nA_i-\alpha_i^n)x_i\|^2$ and weak duality (ESANN'99, Eqs. (5)–(6))
-- statement:
--   This formalizes the dual of the Weston–Watkins multi-class SVM (*Support vector machines for multi-class pattern recognition*, ESANN 1999, Section 3, Eqs. (5)–(6), p. 221). It proves weak duality and gives the dual objective in closed form, with one correction to the printed formula.
--
--   **Primal.** Let $x_1,\dots,x_\ell$ be points of a real inner product space with labels $y_i\in\{1,\dots,k\}$, and let $C\in\mathbb R$. A point $(w,b,\xi)$ is feasible for (2)–(3) if, for all $i$ and $m\neq y_i$,
--   $$
--   \langle w_{y_i},x_i\rangle+b_{y_i}\ \ge\ \langle w_m,x_i\rangle+b_m+2-\xi_i^m,\qquad\xi_i^m\ge0 .
--   $$
--   Its objective is
--   $$
--   \phi(w,b,\xi)=\frac12\sum_m\|w_m\|^2+C\sum_i\sum_{m\neq y_i}\xi_i^m .
--   $$
--
--   **Dual.** Let $\alpha_i^m$ satisfy the constraints (6): $\alpha_i^{y_i}=0$, $0\le\alpha_i^m\le C$, and $\sum_i\alpha_i^n=\sum_ic_i^nA_i$ for every class $n$. Here $A_i=\sum_m\alpha_i^m$, and $c_i^n=1$ if $y_i=n$ and $c_i^n=0$ otherwise. Set
--   $$
--   W(\alpha)=2\sum_{i,m}\alpha_i^m+\sum_{i,j}\Big[-\tfrac12c_j^{y_i}A_iA_j+\sum_m\big(\alpha_i^m\alpha_j^{y_i}-\tfrac12\alpha_i^m\alpha_j^m\big)\Big]\langle x_i,x_j\rangle .
--   $$
--
--   **Statement.**
--
--   1. $W(\alpha)=2\sum_{i,m}\alpha_i^m-\frac12\sum_n\big\|\sum_i(c_i^nA_i-\alpha_i^n)x_i\big\|^2$.
--   2. (Weak duality) $W(\alpha)\le\phi(w,b,\xi)$ for every feasible primal point and every $\alpha$ satisfying (6).
--
--   The vectors $\sum_i(c_i^nA_i-\alpha_i^n)x_i$ are the weight vectors $w_n$ of the decision function (7).
--
--   **Remark on the source.** The paper prints (5) as $2\sum_{i,m}\alpha_i^m+\sum_{i,j,m}\big[-\frac12c_j^{y_i}A_iA_j+\alpha_i^m\alpha_j^{y_i}-\frac12\alpha_i^m\alpha_j^m\big](x_i\cdot x_j)$. Read literally, the term $-\frac12c_j^{y_i}A_iA_j$ does not depend on $m$, so it is counted $k$ times. The Lagrangian dual has this term summed over $i,j$ only, as above.
-- source:
--   Weston and Watkins, Support Vector Machines for Multi-Class Pattern Recognition, ESANN 1999, pp. 219-224, https://www.esann.org/sites/default/files/proceedings/legacy/es1999-461.pdf, Section 3, Lagrangian and dual (5)-(7), p. 221 (the term -1/2 c_j^{y_i} A_i A_j belongs to the sum over i,j only)

import Mathlib

namespace FoundationsML.MultiClass

open Finset

theorem weston_watkins_dual_weak_duality {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {l k : ℕ}
    (x : Fin l → E) (y : Fin l → Fin k) (C : ℝ)
    (w : Fin k → E) (b : Fin k → ℝ) (ξ : Fin l → Fin k → ℝ)
    (hξ : ∀ i m, m ≠ y i → 0 ≤ ξ i m)
    (hfeas : ∀ i m, m ≠ y i →
      inner ℝ (w m) (x i) + b m + 2 - ξ i m ≤ inner ℝ (w (y i)) (x i) + b (y i))
    (α : Fin l → Fin k → ℝ) (hαy : ∀ i, α i (y i) = 0)
    (hα0 : ∀ i m, 0 ≤ α i m) (hαC : ∀ i m, α i m ≤ C)
    (hαb : ∀ n, ∑ i, α i n = ∑ i, (if y i = n then 1 else 0) * ∑ m, α i m) :
    let A : Fin l → ℝ := fun i => ∑ m, α i m
    let c : Fin l → Fin k → ℝ := fun i n => if y i = n then 1 else 0
    let W : ℝ := 2 * ∑ i, ∑ m, α i m +
      ∑ i, ∑ j, (-(1 / 2) * c j (y i) * A i * A j +
        ∑ m, (α i m * α j (y i) - 1 / 2 * α i m * α j m)) * inner ℝ (x i) (x j)
    -- the dual objective is `2 Σ α - ½ Σₙ ‖Σᵢ (cᵢⁿ Aᵢ - αᵢⁿ) xᵢ‖²`
    W = 2 * ∑ i, ∑ m, α i m - 1 / 2 * ∑ n, ‖∑ i, (c i n * A i - α i n) • x i‖ ^ 2 ∧
    -- weak duality
    W ≤ 1 / 2 * ∑ m, ‖w m‖ ^ 2 + C * ∑ i, ∑ m, (if m = y i then 0 else ξ i m) := by sorry

end FoundationsML.MultiClass
