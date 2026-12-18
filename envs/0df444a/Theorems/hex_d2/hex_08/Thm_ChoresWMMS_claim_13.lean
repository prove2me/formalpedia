-- Prove2me | Theorems.hex_d2.hex_08.Thm_ChoresWMMS_claim_13
-- name    : ChoresWMMS.claim_13
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:52:23.930394+00:00
-- url     : https://prove2.me/theorems/d208a310-2c59-55ef-bd15-5cd281953a51
-- title:
--   Claim 13 — β_i < 1 for every i ∈ [k−1] (corrected: M_i^2 cost)
-- statement:
--   For $0<\epsilon<1$ and every integer $k>4/\epsilon^2$, let $X$ be a fractional allocation of the Theorem 4 instance in which every agent pays at most $\beta\,\mathrm{WMMS}$ for some $\beta<2-\epsilon$, which satisfies Observation 1 (no agent of a group $j>i$ receives any part of an item of $B_{i+1}$) and Observation 2 (if some agent of $G_{i+1}$ receives part of an item of $M^2_{i+1}$, then no agent of $G_i$ receives any part of an item outside $M_1\cup\dots\cup M_{i+1}$), for every $i\in[k-1]$. Then $\beta_i<1$ for all $i\in[k-1]$. (As in the paper, the claim is a step of the proof by contradiction of Theorem 4, whose final linear-programming estimate on p. 34 shows that no such $X$ exists; the hypotheses therefore never hold together.) (The base case of the paper's proof reads 'Assume $\beta_1\le 1$', meant as $\beta_1=1$; this does not affect the statement.)
--
--   Differences from the source:
--   - correction: p. 16: a group-i agent pays 2^{i−2}/(2n_i) = w_i on M_i^2 (the formula equals w_i/2) → a group-i agent pays w_i on M_i^2 (T4.cost); reason: Figure 2 (bar w_i over M_i^2), Lemma 2's partition (each agent of G_i gets one item of M_i^2 at cost equal to her weight), Property 2 (v_{i+1}(e') = w_{i+1} > w_{i+1}/2 on M^2_{i+1}) and Claim 13's estimate v_p(M_p^2) = 2^{p−2} all use w_i; with w_i/2 Property 2 fails
--   - reading: 'let k > 4/ϵ² be a sufficiently large integer' → every integer k > 4/ϵ² (with the implied instance [NeZero k]); reason: the proof uses only k > 4/ϵ² and Δ = 2^k (planning decision)
--   - encoding: arbitrary partitions M_i = M_i^1 ∪ M_i^2 and arbitrary T_i ⊆ M_i^1 → M_i^1 and M_i^2 are separate index blocks and T_i is the first |T_i| items of M_i^1; reason: all choices give isomorphic instances
--   - reading: X is the fractional allocation obtained from A 'without loss of generality' by Properties 1-2, satisfying Observations 1-2 → the conclusions of Observation 1 and Observation 2 for X are explicit hypotheses; X is better than (2 − ϵ)-WMMS; reason: proof-internal claim carries its context (trap 25; planning decision)
-- source:
--   arXiv:2510.06581v2, Claim 13, p. 33

import Definitions.hex_2b.hex_5c.Def_ChoresWMMS_LowerBound

namespace ChoresWMMS

/-- Claim 13 (arXiv:2510.06581v2, p. 33): in the instance of Theorem 4 (`0 < ϵ < 1`, integer
`k > 4/ϵ²`), let `X` be a fractional allocation in which every agent pays at most `β · WMMS`
for some `β < 2 − ϵ`, and which satisfies the conclusions of Observation 1 (no agent of a group
`j > i` gets any part of `B_{i+1}`) and of Observation 2 (if some agent of `G_{i+1}` gets part of
`M²_{i+1}`, no agent of `G_i` gets any part of an item outside `M_1 ∪ ⋯ ∪ M_{i+1}`). Then
`β_i < 1` for all `i ∈ [k − 1]`. -/
theorem claim_13 (ϵ : ℝ) (hϵ0 : 0 < ϵ) (hϵ1 : ϵ < 1) (k : ℕ) [NeZero k]
    (hk : 4 / ϵ ^ 2 < k) (X : FractionalAllocation (T4Agent k) (T4Item k)) (β : ℝ)
    (hβ : β < 2 - ϵ)
    (hX : ∀ a, fracCost (thm4Instance k) X a ≤ β * WMMS (thm4Instance k) a)
    (hobs1 : ∀ i, 1 ≤ i → i ≤ k - 1 → ∀ x : T4Item k, T4.inB (i + 1) x = true →
      ∀ a : T4Agent k, i < T4.agentGroup a → X.f a x = 0)
    (hobs2 : ∀ i, 1 ≤ i → i ≤ k - 1 →
      (∃ x : T4Item k, T4.isM2 (i + 1) x = true ∧
        ∃ a : T4Agent k, T4.agentGroup a = i + 1 ∧ 0 < X.f a x) →
      ∀ a' : T4Agent k, T4.agentGroup a' = i → ∀ x' : T4Item k, i + 1 < T4.itemGroup x' →
        X.f a' x' = 0)
    (i : ℕ) (hi1 : 1 ≤ i) (hik : i ≤ k - 1) :
    betaShare k X i < 1 := by sorry

end ChoresWMMS
