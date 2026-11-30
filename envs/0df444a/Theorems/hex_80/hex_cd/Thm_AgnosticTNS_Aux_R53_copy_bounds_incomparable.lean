-- Prove2me | Theorems.hex_80.hex_cd.Thm_AgnosticTNS_Aux_R53_copy_bounds_incomparable
-- name    : AgnosticTNS.Aux.R53.copy_bounds_incomparable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:20:58.128254+00:00
-- url     : https://prove2.me/theorems/80cd21f6-19fe-508d-ad3f-0ffc3a1a7aa8
-- title:
--   Neither copy bound $d^4\chi^4n^9/\epsilon^9$ nor $n^7\chi^{12}/\epsilon^{12}$ dominates (Remark 5.3)
-- statement:
--   This is the comparison claim of Remark 5.3 of Caro–McHugh–Strelchuk (comparison on paths): the copy bound (5.8) of Corollary 5.2 on paths and the copy bound of the closest-MPS learner of [LCH25] do not dominate each other, even up to constant factors.
--
--   Fix the local dimension $d\ge1$. Writing the two displayed bounds (without logarithmic factors) as
--   $$
--   B_{\mathrm{ours}}(n,\chi,\epsilon)=\frac{d^4\chi^4n^9}{\epsilon^9},\qquad B_{\mathrm{LCH}}(n,\chi,\epsilon)=\frac{n^7\chi^{12}}{\epsilon^{12}},
--   $$
--   for every constant $C>0$ there are parameters $n\ge1$, $\chi\ge1$, $0<\epsilon\le1$ with $B_{\mathrm{ours}}>C\,B_{\mathrm{LCH}}$, and there are parameters with $B_{\mathrm{LCH}}>C\,B_{\mathrm{ours}}$.
--
--   The first bound has smaller exponents of $\chi$ and $1/\epsilon$ but a larger exponent of $n$: the ratio is $B_{\mathrm{ours}}/B_{\mathrm{LCH}}=d^4n^2\epsilon^3/\chi^8$, which is unbounded as $n\to\infty$ and tends to $0$ as $\chi\to\infty$.
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission #1106), Remark 5.3 (Comparison on paths), Eq. (5.8), p.40

import Mathlib

namespace AgnosticTNS.Aux.R53

theorem copy_bounds_incomparable (d : ℕ) (hd : 1 ≤ d) (C : ℝ) (hC : 0 < C) :
    (∃ (n χ : ℕ) (ε : ℝ), 1 ≤ n ∧ 1 ≤ χ ∧ 0 < ε ∧ ε ≤ 1 ∧
      C * ((n : ℝ) ^ 7 * (χ : ℝ) ^ 12 / ε ^ 12) < (d : ℝ) ^ 4 * (χ : ℝ) ^ 4 * (n : ℝ) ^ 9 / ε ^ 9) ∧
    (∃ (n χ : ℕ) (ε : ℝ), 1 ≤ n ∧ 1 ≤ χ ∧ 0 < ε ∧ ε ≤ 1 ∧
      C * ((d : ℝ) ^ 4 * (χ : ℝ) ^ 4 * (n : ℝ) ^ 9 / ε ^ 9) < (n : ℝ) ^ 7 * (χ : ℝ) ^ 12 / ε ^ 12) := by sorry

end AgnosticTNS.Aux.R53
