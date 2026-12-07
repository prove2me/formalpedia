-- Prove2me | Theorems.hex_d4.hex_a0.Thm_ObfArbQC_lemma_3_12
-- name    : ObfArbQC.lemma_3_12
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:27:20.132469+00:00
-- url     : https://prove2.me/theorems/d4a048cd-3036-5d8f-bcee-4dceeb4f4832
-- title:
--   Lemma 3.12: post-quantum PRFs give post-quantum PRPs over any $[d]$, $d\le 2^{\mathrm{poly}(\lambda)}$
-- statement:
--   Assume post-quantum pseudorandom functions exist. Then for every function $d=d(\lambda)$ with $d(\lambda)\le 2^{q(\lambda)}$ for a polynomial $q$ (not necessarily a power of two), a post-quantum pseudorandom permutation over $[d]$ exists (Definition 3.9): efficient deterministic algorithms $\mathsf{PRP},\mathsf{PRP}^{-1}$ such that $\mathsf{PRP}(k,\cdot)$ and $\mathsf{PRP}^{-1}(k,\cdot)$ are mutually inverse permutations of $[d]$ for every key $k\in\{0,1\}^\lambda$, and every QPT adversary making quantum queries to both distinguishes them from $(P,P^{-1})$, $P$ a uniformly random permutation of $[d]$, with negligible advantage.
--
--   This supplies the pseudorandom permutation of $[d]$ fixing $\{0,1\}^n\setminus[d]$ in Construction 1.
--
--   Differences from the source:
--   - reading: d(λ) ≤ O(2^{poly(λ)}) → d(λ) ≤ 2^{q(λ)} for a polynomial q; reason: the constant factor is absorbed into the polynomial
--   - reading: post-quantum PRFs exist → a post-quantum PRF exists for all polynomially bounded input and output lengths; reason: the proof uses PRFs with the converter's lengths m(λ), m'(λ)
--   - reading: efficient deterministic algorithms PRP, PRP^{-1} over [d] → polynomial-time algorithms that also receive d(λ) in binary; reason: a permutation of [d] cannot be computed without knowing d; for d(λ) not computable in polynomial time no algorithm of 1^λ alone would exist
--   - reading: QPT adversary → non-uniform family of polynomial-size Clifford+T circuits; the assumption is against the same class; reason: the paper does not fix uniformity; non-uniform adversaries with non-uniform security assumptions is the standard pairing and the one under which non-uniform circuit families Q can be handled
--   - encoding: oracles PRP(k,·), P on [d] → XOR oracles on ⌈log₂ d⌉-bit strings that return inputs outside [d] unchanged; reason: both worlds use the same public convention outside [d]
-- source:
--   Huang, Tang, Obfuscation of Arbitrary Quantum Circuits (via Subspace-Preserving Pseudorandom Unitary), arXiv:2601.08969v2, Lemma 3.12 and Definition 3.9, pp. 18-19 (PDF 18-19)

import Mathlib
import Definitions.hex_84.hex_9d.Def_ObfArbQC_Prelim_Compute

set_option autoImplicit false

open scoped Matrix ComplexOrder

noncomputable section

namespace ObfArbQC

open QAlgorithms.Complexity QAdvFew.PoQOracle.Supplement MeasureTheory

/-- **Lemma 3.12** (arXiv:2601.08969v2, p. 19): if post-quantum PRFs exist, then a post-quantum PRP
over `[d]` exists for every (not necessarily power-of-two) `d = d(λ) ≤ O(2^{poly(λ)})`. -/
theorem lemma_3_12 (hPRF : PQPRFExist) (d : ℕ → ℕ)
    (hd : ∃ q : Polynomial ℕ, ∀ lam, d lam ≤ 2 ^ q.eval lam) : PQPRPExists d := by sorry

end ObfArbQC
