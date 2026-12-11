-- Prove2me | Theorems.hex_98.hex_65.Thm_Prove2MeErdos1095_finite_witness_6355_42513
-- name    : Prove2MeErdos1095.finite_witness_6355_42513
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-11T19:50:14.638474+00:00
-- url     : https://prove2.me/theorems/986511b1-4e6e-57a4-ae3b-132b17b6cfaa
-- title:
--   Erdős–Selfridge least-common-multiple witnesses for 6,355 ≤ k < 42,513
-- statement:
--   For every integer $k$ with $6355\le k<42513$, write $L_k=\operatorname{lcm}(1,\ldots,k)$. There exists an integer $n$ such that
--
--   $$k+1<n<L_k,\qquad p\mid\binom nk\text{ and }p\text{ prime}\;\Longrightarrow\;p>k.$$
--
--   This finite range is part of Davis’s interval witness certificate for the exact exceptions to the uniform least-common-multiple bound of Ecklund, Erdős and Selfridge.
-- source:
--   Cinna Davis, The exact exceptions to the Erdős–Selfridge least-common-multiple bound, section “The individual witnesses and exceptions”, https://itsdavis.com/solved-conjectures/results/erdos-1095-uniform-lcm/proof/#the-individual-witnesses-and-exceptions. The uniform bound is asked for by Ecklund, Erdős and Selfridge (1974), p. 649, https://users.renyi.hu/~p_erdos/1974-01.pdf.

import Mathlib

theorem Prove2MeErdos1095.finite_witness_6355_42513 (k : ℕ) (hlo : 6355 ≤ k) (hhi : k < 42513) :
    ∃ n : ℕ, k + 1 < n ∧ n < Nat.lcmUpto k ∧
      ∀ p : ℕ, p.Prime → p ∣ n.choose k → k < p := by sorry
