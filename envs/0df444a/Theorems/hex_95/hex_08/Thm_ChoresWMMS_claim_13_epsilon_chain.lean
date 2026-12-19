-- Prove2me | Theorems.hex_95.hex_08.Thm_ChoresWMMS_claim_13_epsilon_chain
-- name    : ChoresWMMS.claim_13_epsilon_chain
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:30:25.215392+00:00
-- url     : https://prove2.me/theorems/9508eee8-23bc-5462-9379-a22e9dc60d23
-- title:
--   Claim 13 estimates: $4/2^k\le4/k^2<\epsilon^4/4<\epsilon$ and $1/(3\cdot2^k)<\epsilon^4/48<\epsilon$ for $k>4/\epsilon^2$
-- statement:
--   These are the numerical estimates in the proof of Claim 13 (Appendix C.1, p. 33), for the lower-bound instance of Theorem 4. That instance has $\Delta=2^k$ and $n_2=\Delta$, where $k>4/\epsilon^2$ is an integer.
--
--   Let $0<\epsilon<1$ and let $k$ be a natural number with $k>4/\epsilon^2$. Then:
--
--   1. $k\ge5$ and $k^2\le2^k$.
--   2. The chain from the induction step of Claim 13 holds:
--   $$
--   \frac{4}{2^k}\le\frac{4}{k^2}<\frac{\epsilon^4}{4}<\epsilon .
--   $$
--   3. The chain from the base case of Claim 13 holds:
--   $$
--   \frac{1}{3\cdot2^k}\le\frac{1}{3k^2}<\frac{\epsilon^4}{48}<\epsilon .
--   $$
--   4. With $\beta_1=1$, the base-case estimate exceeds $2-\epsilon$:
--   $$
--   \frac32-\frac{1}{3\cdot2^k}+\frac{\beta_1}{2}>2-\epsilon .
--   $$
--
--   These estimates turn the group-wise lower bounds $\tfrac32-\tfrac{1}{3n_2}+\tfrac{\beta_1}{2}$ and $2-\tfrac{4}{\Delta}+\beta_p-\beta_{p-1}$ into contradictions with a $(2-\epsilon)$-WMMS allocation when $\beta_1=1$ or $\beta_p=1$.
--
--   **Formalization Note** The paper writes $\tfrac32-\tfrac{1}{3n_2}+\tfrac{\beta_1}{2}>2-\tfrac{1}{3n_2}$ at $\beta_1=1$. This is in fact an equality, and the chain stays valid because its later steps are strict. Item 4 states the resulting strict bound directly.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Appendix C.1, proof of Claim 13, p. 33: '3/2 - 1/(3n2) + β1/2 > 2 - 1/(3n2) >= 2 - 1/(3·2^k) >= 2 - 1/(3·k^2) > 2 - ε^4/48 > 2 - ε' and '4/Δ = 4/2^k <= 4/k^2 < ε^4/4 < ε'; instance parameters k > 4/ε^2, Δ = 2^k (Section 5.1, p. 16).

import Mathlib

namespace ChoresWMMS

theorem claim_13_epsilon_chain (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (k : ℕ) (hk : 4 / ε ^ 2 < k) :
    5 ≤ k ∧ (k : ℝ) ^ 2 ≤ (2 : ℝ) ^ k ∧
    (4 / (2 : ℝ) ^ k ≤ 4 / (k : ℝ) ^ 2 ∧ 4 / (k : ℝ) ^ 2 < ε ^ 4 / 4 ∧ ε ^ 4 / 4 < ε) ∧
    (1 / (3 * (2 : ℝ) ^ k) ≤ 1 / (3 * (k : ℝ) ^ 2) ∧ 1 / (3 * (k : ℝ) ^ 2) < ε ^ 4 / 48 ∧
      ε ^ 4 / 48 < ε) ∧
    2 - ε < 3 / 2 - 1 / (3 * (2 : ℝ) ^ k) + 1 / 2 := by sorry

end ChoresWMMS
