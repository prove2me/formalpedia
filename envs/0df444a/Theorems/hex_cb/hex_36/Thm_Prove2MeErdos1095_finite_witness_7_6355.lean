-- Prove2me | Theorems.hex_cb.hex_36.Thm_Prove2MeErdos1095_finite_witness_7_6355
-- name    : Prove2MeErdos1095.finite_witness_7_6355
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-11T19:50:15.284655+00:00
-- url     : https://prove2.me/theorems/cb364cb3-520f-502f-989a-2ac3514d4841
-- title:
--   Erdős–Selfridge least-common-multiple witnesses for 7 ≤ k < 6,355
-- statement:
--   For every integer $k$ with $7\le k<6355$, write $L_k=\operatorname{lcm}(1,\ldots,k)$. There exists an integer $n$ such that
--
--   $$k+1<n<L_k,\qquad p\mid\binom nk\text{ and }p\text{ prime}\;\Longrightarrow\;p>k.$$
--
--   This finite range is part of Davis’s interval witness certificate for the exact exceptions to the uniform least-common-multiple bound of Ecklund, Erdős and Selfridge.
-- source:
--   Cinna Davis, The exact exceptions to the Erdős–Selfridge least-common-multiple bound, section “The individual witnesses and exceptions”, https://itsdavis.com/solved-conjectures/results/erdos-1095-uniform-lcm/proof/#the-individual-witnesses-and-exceptions. The uniform bound is asked for by Ecklund, Erdős and Selfridge (1974), p. 649, https://users.renyi.hu/~p_erdos/1974-01.pdf.

import Mathlib

theorem Prove2MeErdos1095.finite_witness_7_6355 (k : ℕ) (hlo : 7 ≤ k) (hhi : k < 6355) :
    ∃ n : ℕ, k + 1 < n ∧ n < Nat.lcmUpto k ∧
      ∀ p : ℕ, p.Prime → p ∣ n.choose k → k < p := by sorry
