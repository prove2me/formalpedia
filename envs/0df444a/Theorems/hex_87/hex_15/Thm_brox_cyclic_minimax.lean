-- Prove2me | Theorems.hex_87.hex_15.Thm_brox_cyclic_minimax
-- name    : brox_cyclic_minimax
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-06T18:56:38.914912+00:00
-- url     : https://prove2.me/theorems/8715c689-2b1e-54fd-8efb-812d0e7485fe
-- title:
--   Brox's cyclic minimax lemma
-- statement:
--   Let $r\ge1$, let $x_0,\dots,x_{r-1}$ and $y_0,\dots,y_{r-1}$ be real numbers with every $y_i\ge0$, $X=\sum_i x_i>0$ and $Y=\sum_i y_i>0$, and let $\alpha>0$. Indices are read cyclically modulo $r$. Then there is a starting index $j$ such that for every $1\le m\le r$
--   $$-\alpha\,x_j+\sum_{i=0}^{m-1}\bigl(y_{j+i}-x_{j+i}\bigr)\;\le\;\max(0,\,Y-X)-\frac{X}{(1+1/\alpha)^{r}-1}.$$
--
--   This is the combinatorial core of T. Brox, Collatz cycles with few descents, Acta Arith. 92 (2000), 181-188 (Lemma 5.1), in a form convenient for applications: with $x_i=(\log_2 3-1)a_i$, $y_i=b_i$ and $\alpha=1/(\log_2 3-1)$ for the runs $(a_i,b_i)$ of a Syracuse valuation word it yields the loss $A_r=(\delta-1)/(\delta^r-1)$, $\delta=\log_2 3$, used in the effective local charge for $3x+k$ arcs.
-- source:
--   T. Brox, Collatz cycles with few descents, Acta Arithmetica 92 (2000), 181-188, Lemma 5.1 (form used in the collatz-frontier area-law program).

import Mathlib

set_option autoImplicit false

open scoped BigOperators

open scoped BigOperators

theorem brox_cyclic_minimax {r : ℕ} (hr : 0 < r) (x y : Fin r → ℝ) (α : ℝ)
    (hα : 0 < α) (hy : ∀ i, 0 ≤ y i)
    (hX : 0 < ∑ i, x i) (hY : 0 < ∑ i, y i) :
    ∃ j : Fin r, ∀ m : ℕ, 1 ≤ m → m ≤ r →
      -α * x j +
          ∑ i ∈ Finset.range m,
            (y ⟨((j : ℕ) + i) % r, Nat.mod_lt _ hr⟩ - x ⟨((j : ℕ) + i) % r, Nat.mod_lt _ hr⟩) ≤
        max 0 ((∑ i, y i) - ∑ i, x i) - (∑ i, x i) / ((1 + 1 / α) ^ r - 1) := by
  sorry
