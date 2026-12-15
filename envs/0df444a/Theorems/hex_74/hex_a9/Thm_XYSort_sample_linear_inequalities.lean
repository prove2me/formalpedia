-- Prove2me | Theorems.hex_74.hex_a9.Thm_XYSort_sample_linear_inequalities
-- name    : XYSort.sample_linear_inequalities
-- status  : Proved
-- author  : @orz
-- created : 2026-12-15T21:05:58.434633+00:00
-- url     : https://prove2.me/theorems/74a99911-bd51-5af0-90ce-78b7286018c5
-- title:
--   Sampling linear inequalities with errors (Claim 4.1)
-- statement:
--   Fix a nonnegative integer $c$. For sufficiently large $n$, take $1\le m\le n^c$ linear inequalities $Az\ge b$ in $q\ge1$ real variables and a positive integer $H$. Choose $s=qH\ell^2$ rows independently and uniformly with replacement, where $\ell=\lceil\log_2(2n)\rceil$.
--
--   Write $V(z)$ for the set of violated rows and $K(z)$ for the number of sampled violations, counting repeated draws. Then
--
--   $$\Pr\left[\forall z\in\mathbb R^q,\quad K(z)\le \frac{s}{2H}\ \Longrightarrow\ |V(z)|\le \frac mH\right]\ge1-n^{-10}.$$
--
--   This allows a solver to violate a small fraction of the sampled inequalities while controlling the error over the whole system.
-- source:
--   Or Zamir, Sorting X + Y in O(n² log log n) Time, https://zamir.prof/pub/xysort.pdf, p. 6, Claim 4.1. The parameter H is any positive integer. The polynomial row bound is written as m ≤ n^c for each fixed exponent c.

import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

open Finset Filter

theorem XYSort.sample_linear_inequalities (c : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ m q H : ℕ, 0 < m → m ≤ n^c → 1 ≤ q → 0 < H →
      ∀ (A : Fin m → Fin q → ℝ) (b : Fin m → ℝ),
      let s := q * H * (Nat.clog 2 (2*n))^2
      ∃ bad : Finset (Fin s → Fin m),
        (bad.card : ℝ) / Fintype.card (Fin s → Fin m) ≤ 1 / (n:ℝ)^10 ∧
        ∀ x ∉ bad, ∀ z : Fin q → ℝ,
          let violated := univ.filter fun i => (∑ j, A i j * z j) < b i
          2 * H * (univ.filter fun t => x t ∈ violated).card ≤ s →
            H * violated.card ≤ m := by sorry
