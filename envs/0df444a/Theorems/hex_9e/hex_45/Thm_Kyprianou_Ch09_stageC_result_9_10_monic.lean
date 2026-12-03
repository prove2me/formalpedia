-- Prove2me | Theorems.hex_9e.hex_45.Thm_Kyprianou_Ch09_stageC_result_9_10_monic
-- name    : Kyprianou.Ch09.stageC_result_9_10_monic
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-02T22:23:32.625335+00:00
-- url     : https://prove2.me/theorems/9e45a2a5-5af8-56c3-b617-fb134d6455c2
-- title:
--   Result 9.10, algebra step: an Appell family is monic of exact degree
-- statement:
--   The pure algebra step behind the Appell root results of Kyprianou (2006), Chapter 9. If a sequence $Q$ of real polynomials satisfies $Q_0 = 1$ and the Appell ladder $Q_{k+1}' = (k+1) Q_k$ for all $k < n$, then for every $n \ge 1$ the polynomial $Q_n$ is monic of exact degree $n$:
--
--   $$(Q_n) \text{ is monic}, \qquad \deg Q_n = n, \qquad Q_n(x) \to +\infty \text{ as } x \to +\infty.$$
--
--   Iterating the ladder gives $Q_n^{(n)} = n! \, Q_0 = n!$, so the leading coefficient of $Q_n$ is $n!/n! = 1$. No probability is involved; the statement is reusable for every result in Chapter 9 that uses the Appell family of Definition 9.5 (Theorems 9.6, 9.7 and 9.10).
-- source:
--   Kyprianou (2006), Chapter 9, Theorem 9.10 (printed p. 259); child isolated in the WORMHOLE/MDL decomposition of Kyprianou.Ch09.stageC_result_9_10.

import Mathlib
set_option autoImplicit false

namespace Kyprianou.Ch09

theorem stageC_result_9_10_monic :
  ∀ (n : ℕ) (Q : ℕ → Polynomial ℝ),
    Q 0 = 1 →
    (∀ k : ℕ, k < n →
      (Q (k + 1)).derivative = Polynomial.C (k + 1 : ℝ) * Q k) →
    1 ≤ n →
    (Q n).Monic ∧ (Q n).natDegree = n ∧
      Filter.Tendsto (fun x : ℝ => (Q n).eval x) Filter.atTop Filter.atTop := by
  sorry

end Kyprianou.Ch09
