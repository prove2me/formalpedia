-- Prove2me | Theorems.hex_87.hex_fb.Thm_FoundationsML_MultiClass_svmstruct_m3n_qp_equivalence
-- name    : FoundationsML.MultiClass.svmstruct_m3n_qp_equivalence
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T07:36:33.54505+00:00
-- url     : https://prove2.me/theorems/87fbb031-7472-4791-ab58-540ebfc08da2
-- title:
--   SVMStruct (9.23) and M3N (9.22) as constrained quadratic programs
-- statement:
--   Let $\mathcal Y$ be a finite label set with at least two elements, $F$ a real inner-product space, $\Phi:\mathcal X\times\mathcal Y\to F$ a joint feature map and $L:\mathcal Y\times\mathcal Y\to[0,\infty)$ a nonnegative loss. Let $(x_1,y_1),\dots,(x_m,y_m)$ be a labeled sample, $C\ge 0$ and $w\in F$. Write
--   $$
--   \Delta_i(y)=\langle w,\Phi(x_i,y_i)-\Phi(x_i,y)\rangle .
--   $$
--
--   1. **SVMStruct (9.23).** The objective
--   $$
--   \tfrac12\|w\|^2+C\sum_{i=1}^m\max_{y\neq y_i}L(y_i,y)\max\bigl(0,1-\Delta_i(y)\bigr)
--   $$
--   is the least value of $\tfrac12\|w\|^2+C\sum_i\xi_i$ over all slack vectors $\xi\in\mathbb R^m$ satisfying
--   $$
--   \xi_i\ge 0,\qquad L(y_i,y)\bigl(1-\Delta_i(y)\bigr)\le\xi_i\quad(i\in[m],\ y\neq y_i).
--   $$
--   2. **M3N (9.22).** The objective
--   $$
--   \tfrac12\|w\|^2+C\sum_{i=1}^m\max_{y\neq y_i}\max\bigl(0,L(y_i,y)-\Delta_i(y)\bigr)
--   $$
--   is the least value of $\tfrac12\|w\|^2+C\sum_i\xi_i$ over all $\xi$ with $\xi_i\ge0$ and $L(y_i,y)-\Delta_i(y)\le\xi_i$ for $y\ne y_i$.
--
--   In both cases the minimum is attained. Minimizing jointly over $(w,\xi)$, this is the statement on p. 235 that SVMStruct (and likewise M3N) "can be equivalently written as a QP" with one linear constraint per pair $(i,y)$: the label set may be exponentially large (or infinite in the general structured setting), which is why the book solves it with an iterative scheme that adds the most violated constraint at each round.
--
--   **Formalization Note** The maxima over $y\neq y_i$ are `Finset.sup'` over `Finset.univ.erase (y i)`, nonempty because `Y` is nontrivial. "Least value" is Mathlib's `IsLeast`, which says the value belongs to the set and bounds it from below.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning (2nd ed., 2018), Section 9.5, pp. 234-235, problems (9.22) and (9.23), and the remark that (9.23) can be equivalently written as a QP

import Mathlib

namespace FoundationsML.MultiClass

theorem svmstruct_m3n_qp_equivalence {X Y F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [Fintype Y] [DecidableEq Y] [Nontrivial Y] {m : ℕ}
    (Φ : X → Y → F) (L : Y → Y → ℝ) (hL : ∀ a b, 0 ≤ L a b) (C : ℝ) (hC : 0 ≤ C)
    (x : Fin m → X) (y : Fin m → Y) (w : F) :
    IsLeast {v : ℝ | ∃ ξ : Fin m → ℝ, (∀ i, 0 ≤ ξ i) ∧
        (∀ i, ∀ y' ≠ y i, L (y i) y' * (1 - inner ℝ w (Φ (x i) (y i) - Φ (x i) y')) ≤ ξ i) ∧
        v = (1 / 2) * ‖w‖ ^ 2 + C * ∑ i, ξ i}
      ((1 / 2) * ‖w‖ ^ 2 + C * ∑ i, (Finset.univ.erase (y i)).sup'
        Finset.univ_nontrivial.erase_nonempty
        (fun y' => L (y i) y' * max 0 (1 - inner ℝ w (Φ (x i) (y i) - Φ (x i) y')))) ∧
    IsLeast {v : ℝ | ∃ ξ : Fin m → ℝ, (∀ i, 0 ≤ ξ i) ∧
        (∀ i, ∀ y' ≠ y i, L (y i) y' - inner ℝ w (Φ (x i) (y i) - Φ (x i) y') ≤ ξ i) ∧
        v = (1 / 2) * ‖w‖ ^ 2 + C * ∑ i, ξ i}
      ((1 / 2) * ‖w‖ ^ 2 + C * ∑ i, (Finset.univ.erase (y i)).sup'
        Finset.univ_nontrivial.erase_nonempty
        (fun y' => max 0 (L (y i) y' - inner ℝ w (Φ (x i) (y i) - Φ (x i) y')))) := by sorry

end FoundationsML.MultiClass
