-- Prove2me | Theorems.hex_b0.hex_88.Thm_CityToy_random_rank
-- name    : CityToy.random_rank
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-05T14:45:11.903354+00:00
-- url     : https://prove2.me/theorems/b088d78c-ae34-595e-a3bb-2df4b221ddbe
-- title:
--   Random samples have full rank
-- statement:
--   Let $F$ be a finite field with $q$ elements, let $m\in\mathbb N$, and fix any permutation $\pi$ of $F\times F$. For uniform functions $f_1,\dots,f_m:F\to F$,
--   $$\Pr_{f}\Bigl[\operatorname{rank}\ \mathrm{incidence}\bigl(i\mapsto\mathrm{permGraph}_\pi(f_i)\bigr)<q^2-q+1\Bigr]\ \le\ q^{q^2}\Bigl(1-\frac1q\Bigr)^m.$$
--
--   This is the statistical half of the rank attack: permuted graphs of random functions reach the maximal rank $q^2-q+1$ except with probability exponentially small in $m$.
-- source:
--   K. Blackwell, M. Wootters, A Note on the Permuted Puzzles Toy Conjecture, https://arxiv.org/abs/2108.07885 (rank attack); E. Boyle, J. Holmgren, F. Ma, M. Weiss, On the Security of Doubly Efficient PIR, https://eprint.iacr.org/2021/1113 (independent attack); E. Boyle, Y. Ishai, R. Pass, M. Wootters, Can We Access a Database Both Locally and Privately?, TCC 2017, https://eprint.iacr.org/2017/567 (Toy Conjecture 4.6)

import Definitions.hex_d5.hex_ca.Def_CityToy

namespace CityToy

/-- **Random samples have full rank.** For `m` uniform functions `fᵢ : F → F` and any
permutation `π` of `F × F`, the incidence matrix of the permuted graphs has rank below
`q² - q + 1` (`q = |F|`) with probability at most `q^(q²) · (1 - 1/q)^m`. -/
theorem random_rank {F : Type} [Field F] [Fintype F] [DecidableEq F] (m : ℕ)
    (π : Equiv.Perm (F × F)) :
    prob (fun f : Fin m → F → F =>
        (incidence F (fun i => permGraph F π (f i))).rank <
          Fintype.card F ^ 2 - Fintype.card F + 1) ≤
      (Fintype.card F : ℝ) ^ (Fintype.card F ^ 2) * (1 - 1 / (Fintype.card F : ℝ)) ^ m := by
  sorry

end CityToy
