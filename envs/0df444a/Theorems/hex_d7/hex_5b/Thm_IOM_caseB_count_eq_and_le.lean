-- Prove2me | Theorems.hex_d7.hex_5b.Thm_IOM_caseB_count_eq_and_le
-- name    : IOM.caseB_count_eq_and_le
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-27T13:36:57.432808+00:00
-- url     : https://prove2.me/theorems/d75b7158-6ce5-4279-81c3-75cdba8803c1
-- title:
--   Appendix D — the count of Case (B) is (q − 1)(σ + q)
-- statement:
--   Let $q$ be a natural number and $m_1, \ldots, m_q$ natural numbers. Then
--   $$\sum_{1 \le i \le q} \big((m_1 + 1) + \cdots + (m_{i-1} + 1) + (i - 1)(m_i + 1)\big) = (q - 1) \sum_{1 \le i \le q} (m_i + 1),$$
--   and, for every $\sigma$ with $m_1 + \cdots + m_q \le \sigma$, the right-hand side is at most $(q - 1)(\sigma + q)$. Here $q - 1$ is truncated at $0$ (it is $0$ when $q = 0$, as is the empty sum).
-- source:
--   Iwata, T., Ohashi, K., Minematsu, K., Breaking and Repairing GCM Security Proofs, in: Advances in Cryptology – CRYPTO 2012, Lecture Notes in Computer Science 7417, Springer, 2012, 31–49, https://doi.org/10.1007/978-3-642-32009-5_3 (full version: IACR ePrint 2012/438, https://eprint.iacr.org/2012/438, whose page numbers are cited), pp. 23–24, Appendix D, the count of Case (B)

import Mathlib.Algebra.BigOperators.Fin

namespace IOM

theorem caseB_count_eq_and_le (q : ℕ) (m : Fin q → ℕ) :
    ∑ i : Fin q, (∑ i' : Fin q with i' < i, (m i' + 1) + (i : ℕ) * (m i + 1)) =
      (q - 1) * ∑ i : Fin q, (m i + 1) ∧
    ∀ σ, ∑ i : Fin q, m i ≤ σ → (q - 1) * ∑ i : Fin q, (m i + 1) ≤ (q - 1) * (σ + q) := by sorry

end IOM
