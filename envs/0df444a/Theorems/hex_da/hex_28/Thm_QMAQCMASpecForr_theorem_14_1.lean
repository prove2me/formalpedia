-- Prove2me | Theorems.hex_da.hex_28.Thm_QMAQCMASpecForr_theorem_14_1
-- name    : QMAQCMASpecForr.theorem_14_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:46:13.645958+00:00
-- url     : https://prove2.me/theorems/da286add-6772-5c24-816f-33bd6c448649
-- title:
--   Theorem 14.1 (p. 86): every poly-query, poly-witness classical-witness algorithm misclassifies some spectral Forrelation instance
-- statement:
--   For every constant $a>0$ there is $n_0$ such that for all $n\ge n_0$, all $q,t\le an^a$ and every binary-output quantum query algorithm $\mathcal A$ with a $q$-bit classical witness making $t$ queries to oracles $(S,U)$ of size $n$, there is a pair $(S^*,U^*)$ of size $n$ such that either $(S^*,U^*)$ is at least $\frac{59}{100}$-spectrally Forrelated but $\mathbb P[\mathcal A^{(S^*,U^*)}(w)=1]<\frac23$ for every witness $w$ (229), or $(S^*,U^*)$ is at most $\frac{57}{100}$-spectrally Forrelated but $\mathbb P[\mathcal A^{(S^*,U^*)}(\tilde w)=1]>\frac13$ for some witness $\tilde w$ (230).
--
--   Differences from the source:
--   - reading: 'let n_0 be the smallest integer such that for all n >= n_0 both Theorem 6.2 and Theorem 9.1 apply', with t(n), q(n) <= a n^a for n >= n_0 → there exists n_0 depending only on a; reason: the definition is circular (neither theorem has a size threshold and the hypothesis on t, q already refers to n_0); the content is the existence of a threshold depending on a
--   - reading: functions t(n), q(n) <= a n^a → at each n >= n_0, all values q, t <= a n^a; reason: the statement concerns each n separately
--   - reading: 'making t(n) queries to the oracles (S, U)' → exactly t oracle gates in total, each to S or to U (A.T = t); reason: Definition 5.1 counts oracle gates; padding makes 'at most' equivalent
--   - encoding: quantum query algorithm over a fixed universal gate set on qubits (Definitions 5.1-5.2), output qubit measured → arbitrary unitaries V_0..V_T on C^{{0,1} x {0,1}^n x W} for a finite workspace W, interleaved with labelled phase-oracle gates; the output qubit is the query bit b; reason: p. 23 places no restriction on the interleaved unitaries; a finite workspace embeds into qubits; measuring a fixed qubit is the same up to a swap
--   - encoding: oracles S, U : {0,1}^n -> {0,1} → their sets of 1-inputs (Finset); reason: Remark 5.8
-- source:
--   arXiv:2511.09551v2, Theorem 14.1, p. 86

import Mathlib
import Definitions.hex_61.hex_ef.Def_QMAQCMASpecForr_QueryModel

set_option autoImplicit false

namespace QMAQCMASpecForr

open scoped BigOperators ComplexOrder
open Matrix Classical

/-- **Theorem 14.1** (arXiv:2511.09551v2, p. 86). For every constant `a > 0` there is a threshold
`n₀` such that for all `n ≥ n₀`, all `q, t ≤ a n^a` and every binary-output quantum query algorithm
`A` with a `q`-bit classical witness making `t` queries to the oracles `(S, U)` of size `n`, some
pair `(S*, U*)` is misclassified: either it is at least `59/100`-spectrally Forrelated and every
witness is accepted with probability `< 2/3` (229), or it is at most `57/100`-spectrally Forrelated
and some witness is accepted with probability `> 1/3` (230). -/
theorem theorem_14_1 (a : ℝ) (ha : 0 < a) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ q t : ℕ, (q : ℝ) ≤ a * (n : ℝ) ^ a →
      (t : ℝ) ≤ a * (n : ℝ) ^ a →
      ∀ (Anc : Type) [Fintype Anc] [DecidableEq Anc] [Inhabited Anc]
        (A : QAlg n ((Fin q → Bool) × Anc)), A.T = t →
        ∃ S U : Finset (Cube n),
          ((59 : ℝ) / 100 ≤ SF S U ∧ ∀ w, accC A S U w < (2 : ℝ) / 3) ∨
          (SF S U ≤ (57 : ℝ) / 100 ∧ ∃ w, (1 : ℝ) / 3 < accC A S U w) := by sorry

end QMAQCMASpecForr
