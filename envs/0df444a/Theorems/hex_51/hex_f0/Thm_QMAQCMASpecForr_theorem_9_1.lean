-- Prove2me | Theorems.hex_51.hex_f0.Thm_QMAQCMASpecForr_theorem_9_1
-- name    : QMAQCMASpecForr.theorem_9_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:52:47.8975+00:00
-- url     : https://prove2.me/theorems/51f0b3b1-1ce5-526a-895e-d2b951b402e2
-- title:
--   Theorem 9.1 (corrected: Strong includes y = 0^n) (p. 41): sampling probability upper bound for U-only algorithms
-- statement:
--   For all $v,t$ and every quantum algorithm that queries only the oracle $U$, makes $T=vt$ queries and then outputs $v$ strings, if $(S,U)\sim\mathsf{Strong}$ ($\kappa=1/10$), the probability that the $v$ outputs are pairwise distinct elements of $S$ is at most $2\Big(\frac{4v((vt)^{30}+v(vt)^{20})\sqrt\ell}{2^{n/4}}\Big)^v+\Big(\big(\frac{(vt)^4}{\ell^{1/32}}\big)^v+e^{-5vt}\Big)^2$ (54). Theorem 1.6 of the introduction is an informal restatement.
--
--   Differences from the source:
--   - generalization: algorithms making t queries per output → every U-only algorithm making T = vt queries and then outputting v strings; reason: the paper proves this stronger model (p. 41); an algorithm with t queries per output stores its outputs and is one of these
--   - generalization: algorithms that output v distinct outputs → every algorithm, the event being 'the outputs are pairwise distinct and all in S'; reason: for an algorithm whose outputs are always distinct the event is the paper's
--   - correction: Definition 7.2(b): each y in {0,1}^n \ {0^n} is added to U with probability 1 - (1/2)e^{-kappa gamma_y} → every y including 0^n (probability 1 - (1/2)e^{-kappa l} at y = 0^n); reason: evidence: the remark after Definition 7.2 (p. 32) gives 0^n the probability 1 - e^{kappa l}/2 (sign typo); the proof of Claim 7.8 uses E_U[Pi_U] = Diag(1 - (1/2)e^{-kappa gamma_y}) over all y (p. 35); the purification (86) ranges over all y (p. 52). Under the literal (b), Claim 7.8 fails at kappa = 0 (A^S = id/2 > M^S = id/2 - |+^n><+^n|/2) and Lemma 11.2 fails for a query at 0^n
--   - encoding: quantum query algorithm over a fixed universal gate set on qubits (Definitions 5.1-5.2), output qubit measured → arbitrary unitaries V_0..V_T on C^{{0,1} x {0,1}^n x W} for a finite workspace W, interleaved with labelled phase-oracle gates; the output qubit is the query bit b; reason: p. 23 places no restriction on the interleaved unitaries; a finite workspace embeds into qubits; measuring a fixed qubit is the same up to a swap
--   - encoding: multiset S = {s_1,...,s_l} and probabilities over Strong → l-tuple s (distinct elements elems s) and finite sums of the explicit probability weights; reason: Definition 7.2(a) samples the s_i independently; Section 5.3 applies set operations to distinct elements
-- source:
--   arXiv:2511.09551v2, Theorem 9.1, p. 41

import Mathlib
import Definitions.hex_61.hex_ef.Def_QMAQCMASpecForr_QueryModel
import Definitions.hex_ba.hex_53.Def_QMAQCMASpecForr_Purify

set_option autoImplicit false

namespace QMAQCMASpecForr

open scoped BigOperators ComplexOrder
open Matrix Classical

/-- **Theorem 9.1 (Sampling probability upper bound)** (arXiv:2511.09551v2, p. 41). For every
quantum algorithm that queries only `U`, makes `T = v·t` queries and then outputs `v` strings, the
probability over `(S, U) ∼ Strong` (`κ = 1/10`) and the algorithm that it outputs `v` distinct
elements of `S` is at most
`2(4v((vt)^{30} + v(vt)^{20})√ℓ / 2^{n/4})^v + (((vt)^4/ℓ^{1/32})^v + e^{−5vt})²` (54). -/
theorem theorem_9_1 (n ℓ v t : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (W : Type) [Fintype W]
    [DecidableEq W] [Inhabited W] (G : UGuesser n v W) (hT : G.alg.T = v * t) :
    strongGuessProb kappa ℓ G ≤
      2 * (4 * (v : ℝ) * (((v : ℝ) * t) ^ 30 + (v : ℝ) * ((v : ℝ) * t) ^ 20) *
          Real.sqrt ℓ / (2 : ℝ) ^ ((n : ℝ) / 4)) ^ v +
        ((((v : ℝ) * t) ^ 4 / (ℓ : ℝ) ^ ((1 : ℝ) / 32)) ^ v +
          Real.exp (-5 * ((v : ℝ) * t))) ^ 2 := by sorry

end QMAQCMASpecForr
