-- Prove2me | Theorems.hex_5b.hex_07.Thm_ModularQMA_theorem_54
-- name    : ModularQMA.theorem_54
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:27:48.920719+00:00
-- url     : https://prove2.me/theorems/5b07b46e-3cde-5ec6-a640-9ea9f4ee4962
-- title:
--   Theorem 54: Protocol 7 is a classically-verifiable (1 − negl, s) argument for QMA with poly(λ) rounds (corrected: s < 1, Magic Square parity, poly-related instances, soundness on growing instances)
-- statement:
--   There is a constant $s<1$ such that for every blind classical delegation scheme $\Pi$ (Definition 38) whose round complexity is polynomial in $\lambda$ and the depth of the delegated circuit, there is a fixed polynomial $\mathrm{poly}$ such that for every QMA promise problem $L$ and every reduction with the guarantees of Lemma 37, Protocol 7 — Protocol 1 under the generalized KLVY compiler with $\Pi$ and a polynomial-time generated circuit implementing honest Alice's measurements — is a (non-succinct) classically-verifiable $(1-\mathrm{negl}(\lambda),s)$ argument for $L$ (Definition 5): its verifier is PPT, completeness holds on instances polynomially related to $\lambda$, every non-uniform QPT prover is accepted with probability $\le s+\mathrm{negl}(\lambda)$ on every sequence of no-instances $x_\lambda$ of polynomially bounded length with $|x_\lambda|\to\infty$; and for every polynomial $q$, for all large $\lambda$, on instances with $|x|\le q(\lambda)$ the number of rounds is at most $\mathrm{poly}(\lambda)$.
--
--   Differences from the source:
--   - generalization: assuming OSP; Protocol 7 uses the blind classical delegation of [BK25] from OSP → for every blind classical delegation scheme satisfying Definition 38 with round complexity poly(depth of the delegated circuit, λ); reason: OSP is used only through Theorem 40 and Claim 41 (p. 51), which provide such a scheme; the paper's protocol is the special case
--   - generalization: the reduction of [MNZ24, Lemma 6.18] (Lemma 37) → every reduction with the guarantees of Lemma 37 (polynomial-time, gap β − α ≥ 1 − negl(|x|), thresholds in [0, 1]); reason: the proof uses only these guarantees; Lemma 37's reduction is a special case
--   - correction: there exists a constant s → there exists a constant s < 1; reason: s = 1 makes the soundness claim empty; p. 52: "Protocol 7 only has constant soundness", amplified by repetition in Theorem 55
--   - correction: Protocol 4 (p. 45): the verifier checks only the agreement of Bob's value with Alice's u_k, "for the k ∈ [3] such that u_k = j"; "Π_{i:a_i=1} v_i" → the verifier also checks the Magic Square parity of Alice's three answers (XOR 0 on a row, 1 on a column), uses the k with i_k = j, and reads products of answer bits as XOR (±1 outcomes); reason: Protocol 4 is "a version of the Mermin-Peres Magic Square game", whose verifier checks the row/column constraint; without it, answering a fixed table of 9 bits wins with probability 1 while Bob's observables are ±1 multiples of the identity, so Lemma 50 fails (DISPROOF.md); u_k = j compares an answer bit with a cell index (typo)
--   - correction: completeness for every x ∈ L_yes (Definition 5, x fixed while λ grows) → completeness uniformly over x ∈ L_yes with |x| ≤ q(λ) and λ ≤ q(|x|), for every polynomial q (one negligible function per q); reason: p. 51: "|x| is always polynomially-related to the security parameter λ"; Lemma 37 gives a gap 1 − negl(|x|), so for a fixed x the honest acceptance probability is 1 − Θ(α(|x|)) − negl(λ), not 1 − negl(λ); excluded: instances whose length is not polynomially related to λ
--   - correction: soundness for any x ∈ L_no and any QPT adversary → for every sequence of no-instances x_λ of polynomially bounded length with |x_λ| → ∞ and every non-uniform QPT prover, acceptance ≤ s + μ(λ), μ negligible and depending on the prover; reason: p. 51: "|x| is always polynomially-related to the security parameter λ"; Lemma 37 bounds the gap only asymptotically (β − α ≥ 1 − negl(|x|)), so a reduction with these guarantees may map a short no-instance to the trivial Hamiltonian H = 0 (α = β = 0 at that length), which the honest strategy wins with probability 1 − negl(λ) > s (counterexample to soundness for a fixed x); excluded: exactly the no-instance sequences with a bounded subsequence of lengths
--   - reading: an argument system for QMA (Definition 5: for any L in QMA) → for every promise problem L with a QMA verifier family V_q (published QMA, 2/3 vs 1/3), a verifier family for L; the polynomials of the statement are fixed before L; reason: the verifier receives L's verifier C as part of its input (Protocol 7); with C fixed per L this is one protocol per L
--   - reading: a QPT prover P(1^λ, |ψ⟩, x) and "there exists a state |ψ⟩" → an honest prover of size poly(λ + |x|) whose private register starts as ψ ⊗ |0…0⟩ for an arbitrary density matrix ψ on polynomially many qubits; reason: Definition 5 lets the state be any state (e.g. several witness copies)
--   - reading: Definition 38 security "for any circuit Q, QPT adversary and two strings x₀, x₁" → for every polynomial-size circuit family Q_λ and string sequences x₀(λ), x₁(λ) of polynomial length; correctness uniformly over x and the reference system; reason: asymptotic reading of a circuit family; fixed Q, x₀, x₁ are constant sequences
--   - reading: soundness error s → acceptance ≤ s + negl(λ); reason: computational soundness; equivalent to ≤ s' for all large λ for any s' > s
--   - reading: the circuit of honest Alice (Definition 44: the QPT circuit performing Alice's measurement of the honest strategy) → some circuit, generated from x in polynomial time, implementing honest Alice's ideal measurements of Protocol 1 on every question; reason: the paper does not fix a circuit
--   - reading: the number of rounds is bounded by poly(λ) for some fixed polynomial → a polynomial fixed after the delegation scheme and before L bounds the rounds for all large λ on instances with |x| ≤ q(λ), for every polynomial q; reason: p. 51: Claim 41 + Claim 45 with |x| polynomially related to λ
--   - reading: Protocol 1: "executes each of the following tests with equal probability" → each test with probability 1/3; a, b, W, cells, rows/columns and w ← D uniformly or by D's sampler; reason: as printed
--   - encoding: a PPT verifier executing the compiled protocol → the verifier is a program; it is PPT if it has the same final classical-quantum state against every prover as a PPT canonical verifier; reason: protocol composition is sequential composition of programs
--   - encoding: QPT provers, PPT verifiers, interactive protocols, measurements and classical messages → provers are `Server`s (message register, private register with arbitrary initial state, one Clifford+T circuit per move); verifiers are programs (coins, uniform samples, classical or quantum messages, measured replies) or canonical verifiers run by one multi-stack machine; communication counts message and reply lengths; reason: standard equivalent model of quantum interactive protocols with deferred measurement; polynomial overhead only
-- source:
--   Bartusek, Liu, Malavolta, A Modular Approach to Succinct Arguments for QMA, arXiv:2606.10408v1, Theorem 54, p. 51

import Mathlib
import Definitions.hex_cb.hex_1b.Def_ModularQMA_KLVY

set_option autoImplicit false

open Matrix
open scoped ComplexOrder
open QMAPerfectCompleteness.Main
open QAlgorithms.Complexity (Str PromiseProblem PolyTimeComputable)

namespace ModularQMA

/-- **Theorem 54** (p. 51). There is a constant `s < 1` such that for every blind classical
delegation scheme (Definition 38) whose round complexity is `poly(D, λ)` in the depth `D` of the
delegated circuit (the scheme from OSP, Theorem 40 and Claim 41), there is a fixed polynomial
`poly` such that for every QMA promise problem `L` and every reduction with the guarantees of
Lemma 37, Protocol 7 (Protocol 1 under the generalized KLVY compiler, with a polynomial-time
generated circuit implementing honest Alice) is a (non-succinct) classically-verifiable
`(1 − negl(λ), s)` argument for `L` (Definition 5; completeness on instances polynomially
related to `λ`, soundness on no-instance sequences with `|x_λ| → ∞`), and its number of rounds is at most
`poly(λ)` (for all large `λ`, on instances of length polynomial in `λ`). -/
theorem theorem_54 : ∃ s : ℝ, s < 1 ∧ ∀ Pi : BDScheme, Pi.IsBlindDelegation →
    Pi.RoundsPolyDepth → ∃ pr : Polynomial ℕ,
      ∀ (L : PromiseProblem) (Vq : Str → Verifier gatesHP), IsQMAVerifierFor L Vq →
      ∀ R : XZReduction, R.IsFor L →
        ∃ A : (x : Str) → AliceCirc (R.ham x).n, (∀ x, (A x).ImplementsHonest) ∧
          (∃ gen : Str → Str, PolyTimeComputable gen ∧ ∀ x, gen x = (A x).toQCirc.encode) ∧
          IsClassicalArgumentP (protocol7 Pi R A) L (fun _ => s) ∧
          ∀ q : Polynomial ℕ, ∃ lam₀ : ℕ, ∀ lam ≥ lam₀, ∀ x : Str, x.length ≤ q.eval lam →
            (protocol7 Pi R A lam x).RoundsWithin (pr.eval lam) := by sorry

end ModularQMA
