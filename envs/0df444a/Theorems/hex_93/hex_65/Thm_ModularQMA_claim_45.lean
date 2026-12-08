-- Prove2me | Theorems.hex_93.hex_65.Thm_ModularQMA_claim_45
-- name    : ModularQMA.claim_45
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:27:53.402898+00:00
-- url     : https://prove2.me/theorems/93659b82-e4c9-5272-bf5f-c08954fe4062
-- title:
--   Claim 45: honest Alice's circuit in Protocol 7 has depth poly(log |x|) (corrected: Magic Square parity check)
-- statement:
--   For every QMA promise problem $L$ and reduction with the guarantees of Lemma 37, there are polynomials $q,P$ and, for every instance $x$, a Clifford+T circuit of size $\le P(|x|)$ that implements honest Alice's measurements of Protocol 1 (on the $n(x)$-qubit Hamiltonian; every question, every reference system) and has depth $\le q(\log|x|+1)$.
--
--   Differences from the source:
--   - reading: the circuit performed by honest Alice has depth poly(log |x|) → there is a polynomial-size circuit over {H, CNOT, T} implementing honest Alice's ideal measurements (outcome-conditioned reference states equal Tr_V[(P_u ⊗ 1)ρ] on every question of Protocol 1) with depth ≤ q(log |x| + 1); reason: the paper does not fix a circuit; depth counts gate layers
--   - generalization: the reduction of [MNZ24] (Lemma 37) → every reduction with the guarantees of Lemma 37; reason: only n = poly(|x|) is used
--   - correction: Protocol 4 (p. 45): the verifier checks only the agreement of Bob's value with Alice's u_k, "for the k ∈ [3] such that u_k = j"; "Π_{i:a_i=1} v_i" → the verifier also checks the Magic Square parity of Alice's three answers (XOR 0 on a row, 1 on a column), uses the k with i_k = j, and reads products of answer bits as XOR (±1 outcomes); reason: Protocol 4 is "a version of the Mermin-Peres Magic Square game", whose verifier checks the row/column constraint; without it, answering a fixed table of 9 bits wins with probability 1 while Bob's observables are ±1 multiples of the identity, so Lemma 50 fails (DISPROOF.md); u_k = j compares an answer bit with a cell index (typo)
--   - encoding: QPT provers, PPT verifiers, interactive protocols, measurements and classical messages → provers are `Server`s (message register, private register with arbitrary initial state, one Clifford+T circuit per move); verifiers are programs (coins, uniform samples, classical or quantum messages, measured replies) or canonical verifiers run by one multi-stack machine; communication counts message and reply lengths; reason: standard equivalent model of quantum interactive protocols with deferred measurement; polynomial overhead only
-- source:
--   Bartusek, Liu, Malavolta, A Modular Approach to Succinct Arguments for QMA, arXiv:2606.10408v1, Claim 45, p. 47

import Mathlib
import Definitions.hex_cb.hex_1b.Def_ModularQMA_KLVY

set_option autoImplicit false

open Matrix
open scoped ComplexOrder
open QMAPerfectCompleteness.Main
open QAlgorithms.Complexity (Str PromiseProblem PolyTimeComputable)

namespace ModularQMA

/-- **Claim 45** (p. 47). The circuit performed by honest Alice in Protocol 7 has depth
`poly(log |x|)`: for every reduction with the guarantees of Lemma 37, there are a polynomial `q`
and, for every instance `x`, a circuit of size polynomial in `|x|` implementing honest Alice's
measurements of Protocol 1 on the `n(x)`-qubit Hamiltonian, of depth at most `q(log |x| + 1)`. -/
theorem claim_45 : ∀ (L : PromiseProblem) (R : XZReduction), R.IsFor L →
    ∃ (q : Polynomial ℕ) (P : Polynomial ℕ) (A : (x : Str) → AliceCirc (R.ham x).n),
      ∀ x, (A x).ImplementsHonest ∧ (A x).toQCirc.size ≤ P.eval x.length ∧
        cDepth (A x).circ ≤ q.eval (Nat.log 2 x.length + 1) := by sorry

end ModularQMA
