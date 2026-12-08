-- Prove2me | Theorems.hex_85.hex_65.Thm_QAdviceGoodCodes_lemma_6_7
-- name    : QAdviceGoodCodes.lemma_6_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:07:26.970849+00:00
-- url     : https://prove2.me/theorems/8565274e-3d5c-5ffa-b0f0-6208ef72db93
-- title:
--   Lemma 6.7 (p. 22): every polynomial QCMA query algorithm misclassifies some CISS instance
-- statement:
--   Let $Good$ be the set of Definition 6.1 (any family of sets of hash functions with $\Pr_H[H\in Good]\ge1-2^{-\lambda}$ for large $\lambda$). For all constants $a>0$ and functions $Q,t$ with $Q(\lambda),t(\lambda)\le a\lambda^a$ for sufficiently large $\lambda$: for sufficiently large $\lambda$, for every quantum query algorithm $\mathcal A$ which takes a classical witness of length $t(\lambda)$ and makes $Q(\lambda)$ queries to the oracle $O[H,E]$ of size $\lambda$, there is an oracle $O[H^*,E^*]$ of size $\lambda$ with $H^*\in Good$ such that
--   1. either $E^*=\{0,1\}^\lambda\times\Sigma^q$ but $\Pr[\mathcal A^{O[H^*,E^*]}(w)=1]<\frac23$ for every witness $w$,
--   2. or $E^*\subseteq F^*\times\Sigma^q$ with $|F^*|\le2^\lambda/3$ (and $|E^*|\le2^\lambda/3$) but some witness $\tilde w$ has $\Pr[\mathcal A^{O[H^*,E^*]}(\tilde w)=1]>\frac13$.
--
--   Differences from the source:
--   - generalization: Good defined from Corollary 5.24's algorithm (the proof uses Pr_H[H ∈ Good] ≥ 1 − 2^{−λ}) → any family Good with Pr_H[H ∈ Good] ≥ 1 − 2^{−λ} for sufficiently large λ; reason: this is the only property of Good the proof uses; Corollary 5.24 gives it for the paper's Good
--   - generalization: case 2: E* ⊆ F* × Σ^q with |F*| ≤ 2^λ/3 → additionally |E*| ≤ 2^λ/3; reason: the proof's E* has fewer than t(λ) elements; the extra conclusion makes O[H*, E*] a NO instance of Definition 6.1, as the diagonalization of Theorem 6.8 needs
--   - reading: quantum query algorithm (Definition 4.1), unbounded time → published query model: unitaries U_0..U_Q interleaved with Q XOR queries, classical input (witness/advice, input string) in a basis state of the workspace, final standard-basis measurement post-processed into the output; reason: Definition 4.1 with unrestricted computation between queries; measurements deferred
--   - reading: "for sufficiently large λ, for all quantum query algorithms 𝒜" → ∀ᶠ λ, ∀ 𝒜 (one threshold for all algorithms); reason: the threshold depends only on a, Q, t
-- source:
--   arXiv:2602.09385v2, Lemma 6.7, p. 22

import Mathlib
import Definitions.hex_03.hex_78.Def_QAdviceGoodCodes_QueryModel

set_option autoImplicit false

namespace QAdviceGoodCodes

/-- **Lemma 6.7** (arXiv:2602.09385v2, p. 22). Let `Good` be the set of Definition 6.1 (here: any
family of sets of hash functions with `Pr_H[H ∈ Good] ≥ 1 − 2^{−λ}` for large `λ`, which the set
defined from Corollary 5.24 satisfies). For all constants `a > 0` and functions `Q, t` with
`Q(λ), t(λ) ≤ aλ^a` for sufficiently large `λ`: for sufficiently large `λ`, for every quantum query
algorithm `𝒜` which takes a classical witness of length `t(λ)` and makes `Q(λ)` queries to the
oracle `O[H, E]` of size `λ`, there is an oracle `O[H*, E*]` of size `λ` with `H* ∈ Good` such that
1. either `E* = {0,1}^λ × Σ^q` but every witness `w` has `Pr[𝒜^{O[H*,E*]}(w) = 1] < 2/3`,
2. or `E* ⊆ F* × Σ^q` with `|F*| ≤ 2^λ/3` (and `|E*| ≤ 2^λ/3`) but some witness `w̃` has
   `Pr[𝒜^{O[H*,E*]}(w̃) = 1] > 1/3`. -/
theorem lemma_6_7 (Good : ∀ lam, Set (Hash lam))
    (hGood : ∀ᶠ lam in Filter.atTop,
      1 - ((2 : ℝ) ^ lam)⁻¹ ≤ hashPr (qOf lam) lam (· ∈ Good lam)) :
    ∀ a : ℝ, 0 < a → ∀ Q t : ℕ → ℕ,
      (∀ᶠ lam in Filter.atTop,
        (Q lam : ℝ) ≤ a * (lam : ℝ) ^ a ∧ (t lam : ℝ) ≤ a * (lam : ℝ) ^ a) →
      ∀ᶠ lam in Filter.atTop, ∀ (Aux : Type) [Fintype Aux] [DecidableEq Aux]
        (A : InputQueryAlg (Xc lam) (ZMod 2) (Fin (t lam) → Bool) Aux Bool), A.alg.T = Q lam →
        ∃ Hs ∈ Good lam, ∃ Es : Set (Xc lam),
          (Es = Set.univ ∧
            ∀ w, A.outProb (toZ2 (cissOracle lam Hs Es)) w (· = true) < (2 : ℝ) / 3) ∨
          (∃ Fs : Set (Fin lam → Bool), Es ⊆ Fs ×ˢ Set.univ ∧ (Fs.ncard : ℝ) ≤ (2 : ℝ) ^ lam / 3 ∧
            (Es.ncard : ℝ) ≤ (2 : ℝ) ^ lam / 3 ∧
            ∃ w, (1 : ℝ) / 3 < A.outProb (toZ2 (cissOracle lam Hs Es)) w (· = true)) := by sorry

end QAdviceGoodCodes
