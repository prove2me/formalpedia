-- Prove2me | Theorems.hex_7a.hex_0b.Thm_QAdviceGoodCodes_lemma_6_4
-- name    : QAdviceGoodCodes.lemma_6_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:07:23.266691+00:00
-- url     : https://prove2.me/theorems/7a0b48b2-45da-59c5-8c59-1520c66504fa
-- title:
--   Lemma 6.4 (p. 21): a QCMA algorithm for CISS yields a query-free guesser
-- statement:
--   Assume a quantum query algorithm $\mathcal A$ takes a $t(\lambda)$-bit classical witness, makes $Q(\lambda)\ge1$ oracle queries and decides the instances of size $\lambda$ of Definition 6.1. Then for all $\ell\le2^\lambda/3$ there is an algorithm $\mathsf{Guesser}$ which makes no queries (its output distribution does not depend on $H$) such that for every $H\in Good$,
--   $$\Pr\Big[\forall i\ne j,\ (x_i,v_i)\ne(x_j,v_j)\ \wedge\ (x_i\|0^{q-\lambda},v_i)\in R_{C_\lambda,H}:\{(x_i,v_i)\}_{i=1}^\ell\leftarrow\mathsf{Guesser}(1^\ell)\Big]\ge2^{-t(\lambda)}\Big(\frac1{144Q(\lambda)^2}\Big)^\ell.$$
--
--   Differences from the source:
--   - generalization: Good, the set of Definition 6.1 (defined from Corollary 5.24's algorithm) → any set Good of hash functions; reason: the argument uses only that the YES and NO instances are taken with H ∈ Good
--   - reading: "a QCMA algorithm 𝒜" for instances of size λ, with a t(λ)-bit witness and Q(λ) queries → a quantum query algorithm with t-bit classical witness and Q queries to O[H, E] that decides the YES/NO instances of Definition 6.1 at size λ with thresholds 2/3 and 1/3; reason: Figure 2's caption ("a successful QCMA verifier for the CISS problem") and the proof use exactly completeness and soundness on these instances
--   - reading: quantum query algorithm (Definition 4.1), unbounded time → published query model: unitaries U_0..U_Q interleaved with Q XOR queries, classical input (witness/advice, input string) in a basis state of the workspace, final standard-basis measurement post-processed into the output; reason: Definition 4.1 with unrestricted computation between queries; measurements deferred
--   - reading: an algorithm Guesser which makes no queries → a sub-probability distribution on ℓ-tuples of {0,1}^λ × Σ^q, chosen before H (∃ Guesser ∀ H ∈ Good); reason: an unbounded query-free algorithm is exactly a distribution on its outputs that does not depend on the oracle
--   - encoding: Q(λ) oracle queries → Q ≥ 1; reason: the Guesser samples j ← {0, …, Q − 1}, which needs Q ≥ 1; a 0-query algorithm is a 1-query algorithm with a dummy query
-- source:
--   arXiv:2602.09385v2, Lemma 6.4, p. 21

import Mathlib
import Definitions.hex_03.hex_78.Def_QAdviceGoodCodes_QueryModel

set_option autoImplicit false

namespace QAdviceGoodCodes

/-- **Lemma 6.4 (Good guessers from QCMA algorithms)** (arXiv:2602.09385v2, p. 21). Assume a
quantum query algorithm `𝒜` takes a `t(λ)`-bit classical witness, makes `Q(λ) ≥ 1` oracle queries
and decides the instances of size `λ` of the code intersection subset size problem
(Definition 6.1). Then for all `ℓ ≤ 2^λ/3` there is an algorithm `Guesser` which makes no queries
(a distribution on `ℓ`-tuples that does not depend on `H`) such that for every `H ∈ Good`,
`Pr[{(x_i, v_i)}_{i=1}^ℓ ← Guesser(1^ℓ) are pairwise distinct with (x_i ‖ 0^{q−λ}, v_i) ∈ R_{C_λ,H}]
≥ 2^{−t(λ)} · (1/(144Q(λ)²))^ℓ`. -/
theorem lemma_6_4 {lam t : ℕ} {Aux : Type} [Fintype Aux] [DecidableEq Aux]
    (Good : Set (Hash lam)) (A : InputQueryAlg (Xc lam) (ZMod 2) (Fin t → Bool) Aux Bool)
    (hQ : 1 ≤ A.alg.T) (hA : DecidesCISS Good A) :
    ∀ ℓ : ℕ, (ℓ : ℝ) ≤ (2 : ℝ) ^ lam / 3 → ∃ D : (Fin ℓ → Xc lam) → ℝ, IsSubDist D ∧
      ∀ H ∈ Good, ((2 : ℝ) ^ t)⁻¹ * (1 / (144 * (A.alg.T : ℝ) ^ 2)) ^ ℓ ≤
        guessSuccQ (qOf lam) lam D H := by sorry

end QAdviceGoodCodes
