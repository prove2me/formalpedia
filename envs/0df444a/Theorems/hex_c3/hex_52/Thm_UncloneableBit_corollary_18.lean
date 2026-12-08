-- Prove2me | Theorems.hex_c3.hex_52.Thm_UncloneableBit_corollary_18
-- name    : UncloneableBit.corollary_18
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:59:08.368339+00:00
-- url     : https://prove2.me/theorems/c352f06b-7f93-5852-b31e-881f48ccfc83
-- title:
--   Corollary 18 (the uncloneable bit): $|\mathfrak c(Q_{\mathcal U(2^n),2})-\frac12|\le Ce^{-\kappa n}$
-- statement:
--   There are $C>0$ and $\kappa>0$ such that for every $n\ge1$ the cloning value of the $2^n$-dimensional Haar-measure encryption satisfies $\big|\mathfrak c(Q_{\mathcal U(2^n),2})-\frac12\big|\le Ce^{-\kappa n}$. In particular $\mathfrak c(Q_{\mathcal U(2^n),2})\to\frac12$, exponentially fast in the number $n$ of qubits. This is the introduction's Theorem 1 (p. 5).
--
--   Differences from the source:
--   - reading: the success probability of any cloning attack approaches 1/2 exponentially in n → ∃ C, κ > 0, ∀ n ≥ 1, |c(Q_{U(2^n),2}) − 1/2| ≤ C e^{−κn}; reason: 'approaches 1/2 exponentially in n' read as the cloning value (the supremum over attacks) converging to 1/2 at an exponential rate; the two-sided bound carries both the limit and the rate, and c(Q) ≥ 1/2
--   - encoding: d = 2^n → k = 2^{n−1}, d = 2k, n ≥ 1; reason: the register {0,1} × [d/2] of Definition 1
--   - encoding: c(Q) = sup_A c(Q, A) → sSup of the success probabilities of all attacks on Fin b, Fin c, b, c ∈ ℕ; reason: the set is nonempty and contained in [0, 1] (the trace terms are probabilities), so sSup is the true supremum
--   - encoding: POVMs {B^k_x}, {C^k_x} for each key k, and c(Q) the supremum over all cloning attacks → POVM families with entrywise measurable key dependence (fields of CloningAttack), and c(Q) the supremum over such attacks; reason: Eq. (2) integrates k ↦ Tr[(B^k_x ⊗ C^k_x)Φ(σ^k_x)], which needs measurability, and the proof of Lemma 2 (p. 6) takes the near-optimal attack with measurable key dependence
-- source:
--   Bhattacharyya, Broadbent and Culf, arXiv:2603.08916v2, Corollary 18, p. 16

import Mathlib
import Definitions.hex_3c.hex_b6.Def_UncloneableBit_Cloning

set_option autoImplicit false

open Matrix ComplexOrder Kronecker MeasureTheory

namespace UncloneableBit

/-- Corollary 18, arXiv:2603.08916v2, p. 16 (the introduction's Theorem 1, p. 5): the success
probability of any cloning attack on `Q_{U(2^n),2}` approaches `1/2` exponentially in `n`. There
are `C, κ > 0` with `|c(Q_{U(2^n),2}) − 1/2| ≤ C e^{−κn}` for every `n ≥ 1`; here `d = 2^n = 2k`
with `k = 2^{n−1}`, and `c(Q)` is the cloning value (supremum over all finite-dimensional
attacks). -/
theorem corollary_18 :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ n : ℕ, 1 ≤ n →
      |cloningValue (haarQECM (2 ^ (n - 1))) - 1 / 2| ≤ C * Real.exp (-(κ * n)) := by sorry

end UncloneableBit
