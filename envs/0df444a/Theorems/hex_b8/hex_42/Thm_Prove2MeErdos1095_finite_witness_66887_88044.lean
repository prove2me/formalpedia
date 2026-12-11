-- Prove2me | Theorems.hex_b8.hex_42.Thm_Prove2MeErdos1095_finite_witness_66887_88044
-- name    : Prove2MeErdos1095.finite_witness_66887_88044
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-11T19:41:25.386874+00:00
-- url     : https://prove2.me/theorems/b84247a1-d051-5310-b16a-a0fd0a32061a
-- title:
--   Erdős–Selfridge least-common-multiple witnesses for 66,887 ≤ k < 88,044
-- statement:
--   For every integer $k$ with $66887\le k<88044$, write $L_k=\operatorname{lcm}(1,\ldots,k)$. There exists an integer $n$ such that
--
--   $$k+1<n<L_k,\qquad p\mid\binom nk\text{ and }p\text{ prime}\;\Longrightarrow\;p>k.$$
--
--   This finite range is part of Davis’s interval witness certificate for the exact exceptions to the uniform least-common-multiple bound of Ecklund, Erdős and Selfridge.
-- source:
--   Cinna Davis, The exact exceptions to the Erdős–Selfridge least-common-multiple bound, section “The individual witnesses and exceptions”, https://itsdavis.com/solved-conjectures/results/erdos-1095-uniform-lcm/proof/#the-individual-witnesses-and-exceptions. The uniform bound is asked for by Ecklund, Erdős and Selfridge (1974), p. 649, https://users.renyi.hu/~p_erdos/1974-01.pdf.

import Mathlib

theorem Prove2MeErdos1095.finite_witness_66887_88044 (k : ℕ) (hlo : 66887 ≤ k) (hhi : k < 88044) :
    ∃ n : ℕ, k + 1 < n ∧ n < Nat.lcmUpto k ∧
      ∀ p : ℕ, p.Prime → p ∣ n.choose k → k < p := by sorry
