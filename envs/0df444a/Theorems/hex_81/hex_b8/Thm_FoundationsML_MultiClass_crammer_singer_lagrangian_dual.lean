-- Prove2me | Theorems.hex_81.hex_b8.Thm_FoundationsML_MultiClass_crammer_singer_lagrangian_dual
-- name    : FoundationsML.MultiClass.crammer_singer_lagrangian_dual
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:46:50.856109+00:00
-- url     : https://prove2.me/theorems/81b8b2f7-6fc0-532c-bf16-4a055966d928
-- title:
--   Lagrangian dual of the multiclass SVM: $L(M,\xi,\eta)=Q(\eta)+\frac\beta2\|M-M^\eta\|^2$, weak duality (Crammer–Singer, Eqs. (8)–(11), App. A)
-- statement:
--   This formalizes the derivation of the dual of the multiclass SVM in Crammer and Singer, *On the algorithmic implementation of multiclass kernel-based vector machines* (JMLR 2001, Section 3, Eqs. (7)–(11), and Appendix A, Eqs. (44)–(48)).
--
--   **Setting.**
--
--   1. The examples are $x_1,\dots,x_m\in\mathbb R^n$ with labels $y_i\in\{1,\dots,k\}$, and $\beta>0$.
--   2. Write $\delta_{ir}=\mathbf 1[y_i=r]$.
--   3. The primal problem (7) minimizes $\frac\beta2\|M\|^2+\sum_i\xi_i$ over matrices $M$ with rows $M_r$ and slacks $\xi$, subject to
--   $$
--   M_{y_i}\cdot x_i+\delta_{ir}-M_r\cdot x_i\ge1-\xi_i\qquad\text{for all }i,r .
--   $$
--   4. The Lagrangian (8) is
--   $$
--   L(M,\xi,\eta)=\frac\beta2\sum_r\|M_r\|^2+\sum_i\xi_i+\sum_{i,r}\eta_{ir}\big(M_r\cdot x_i-M_{y_i}\cdot x_i-\delta_{ir}+1-\xi_i\big).
--   $$
--
--   Fix dual variables $\eta$ with $\sum_r\eta_{ir}=1$ for every $i$ (Eq. (9)). Put
--   $$
--   M^\eta_r=\beta^{-1}\sum_i(\delta_{ir}-\eta_{ir})x_i\qquad\text{(Eq. (10))},
--   $$
--   $$
--   Q(\eta)=-\frac1{2\beta}\sum_{i,j}(x_i\cdot x_j)\sum_r(\delta_{ir}-\eta_{ir})(\delta_{jr}-\eta_{jr})+\sum_{i,r}\eta_{ir}(1-\delta_{ir})\qquad\text{(App. A)}.
--   $$
--
--   **Statement.**
--
--   1. For all $M,\xi$: $\displaystyle L(M,\xi,\eta)=Q(\eta)+\frac\beta2\sum_r\|M_r-M^\eta_r\|^2$.
--   2. $L(M^\eta,\xi,\eta)=Q(\eta)$ for every $\xi$, so $M^\eta$ minimizes the Lagrangian (Appendix A).
--   3. $Q(\eta)\le L(M,\xi,\eta)$ for all $M,\xi$.
--   4. $Q(\eta)$ equals the dual objective of Eq. (11),
--   $$
--   -\frac1{2\beta}\sum_{i,j}(x_i\cdot x_j)\big(\bar1_{y_i}-\bar\eta_i\big)\cdot\big(\bar1_{y_j}-\bar\eta_j\big)-\sum_i\bar\eta_i\cdot\bar1_{y_i},
--   $$
--   plus the additive constant $m$, which Eq. (11) omits.
--   5. (Weak duality.) If moreover $\eta\ge0$, then $Q(\eta)\le\frac\beta2\|M\|^2+\sum_i\xi_i$ for every primal-feasible $(M,\xi)$.
--
--   Item 1 shows that the classifier is built from the "support patterns" whose label distribution $\eta_i$ is not concentrated on $y_i$. It underlies the reduced problem solved in closed form by Theorem 1 of the paper.
--
--   **Formalization Note.** Vectors are in $\mathbb R^n$, with dot products and squared norms written as coordinate sums.
-- source:
--   Crammer, Singer, On the algorithmic implementation of multiclass kernel-based vector machines, JMLR 2:265-292, 2001 (https://www.jmlr.org/papers/volume2/crammer01a/crammer01a.pdf), Section 3, Eqs. (7)-(11), pp. 269-271, and Appendix A, Eqs. (44)-(48), pp. 289-290

import Mathlib

namespace FoundationsML.MultiClass

open Finset in
theorem crammer_singer_lagrangian_dual {m n k : ℕ} (β : ℝ) (hβ : 0 < β) (x : Fin m → Fin n → ℝ) (y : Fin m → Fin k)
    (η : Fin m → Fin k → ℝ) (hη1 : ∀ i, ∑ r, η i r = 1) :
    let δ : Fin m → Fin k → ℝ := fun i r => if y i = r then 1 else 0
    let L : (Fin k → Fin n → ℝ) → (Fin m → ℝ) → ℝ := fun M ξ =>
      β / 2 * ∑ r, ∑ a, M r a ^ 2 + ∑ i, ξ i +
        ∑ i, ∑ r, η i r * (∑ a, M r a * x i a - ∑ a, M (y i) a * x i a - δ i r + 1 - ξ i)
    let Mη : Fin k → Fin n → ℝ := fun r a => β⁻¹ * ∑ i, (δ i r - η i r) * x i a
    let Q : ℝ := -(1 / (2 * β)) * ∑ i, ∑ j, (∑ a, x i a * x j a) *
        ∑ r, (δ i r - η i r) * (δ j r - η j r) + ∑ i, ∑ r, η i r * (1 - δ i r)
    (∀ M ξ, L M ξ = Q + β / 2 * ∑ r, ∑ a, (M r a - Mη r a) ^ 2) ∧
    (∀ ξ, L Mη ξ = Q) ∧
    (∀ M ξ, Q ≤ L M ξ) ∧
    (Q = (-(1 / (2 * β)) * ∑ i, ∑ j, (∑ a, x i a * x j a) *
        ∑ r, (δ i r - η i r) * (δ j r - η j r) - ∑ i, ∑ r, η i r * δ i r) + m) ∧
    ((∀ i r, 0 ≤ η i r) → ∀ (M : Fin k → Fin n → ℝ) (ξ : Fin m → ℝ),
      (∀ i r, 1 - ξ i ≤ ∑ a, M (y i) a * x i a + δ i r - ∑ a, M r a * x i a) →
      Q ≤ β / 2 * ∑ r, ∑ a, M r a ^ 2 + ∑ i, ξ i) := by sorry

end FoundationsML.MultiClass
