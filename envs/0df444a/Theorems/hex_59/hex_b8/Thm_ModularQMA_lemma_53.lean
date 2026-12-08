-- Prove2me | Theorems.hex_59.hex_b8.Thm_ModularQMA_lemma_53
-- name    : ModularQMA.lemma_53
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:28:01.251679+00:00
-- url     : https://prove2.me/theorems/59b8c99d-c76a-5313-878c-7995b471983d
-- title:
--   Lemma 53: the compiled Hamiltonian test certifies low energy (corrected: negl(λ) for negl(n); Magic Square parity check)
-- statement:
--   There is an absolute constant $C$ such that, for every blind delegation scheme satisfying Definition 38, polynomial-size public circuit for Alice, polynomial-size X/Z Hamiltonian family $H$ and QPT prover succeeding in the compiled Pauli braiding and mixed-versus-pure tests (Protocols 2, 5) with probability $1-\delta$ and in the compiled Hamiltonian test (Protocol 6) with probability $p_H$, there is a negligible $\mu$ such that for every $\lambda$ some state $\rho$ has $\mathrm{Tr}[\rho H]\le(1-p_H)+C\delta^{1/4}+\mu(\lambda)$.
--
--   Differences from the source:
--   - correction: + negl(n), n the number of qubits → + negl(λ), the negligible function depending on the prover; reason: the error comes from the computational steps (Lemma 47) and depends on the prover; for a fixed instance negl(n) is a constant, and a prover that breaks the delegation at small λ makes a uniform negl(n) bound fail; with |x| polynomially related to λ (p. 51) the two coincide
--   - correction: Protocol 4 (p. 45): the verifier checks only the agreement of Bob's value with Alice's u_k, "for the k ∈ [3] such that u_k = j"; "Π_{i:a_i=1} v_i" → the verifier also checks the Magic Square parity of Alice's three answers (XOR 0 on a row, 1 on a column), uses the k with i_k = j, and reads products of answer bits as XOR (±1 outcomes); reason: Protocol 4 is "a version of the Mermin-Peres Magic Square game", whose verifier checks the row/column constraint; without it, answering a fixed table of 9 bits wins with probability 1 while Bob's observables are ±1 multiples of the identity, so Lemma 50 fails (DISPROOF.md); u_k = j compares an answer bit with a cell index (typo)
--   - generalization: a prover in Protocol 7, i.e. Protocol 1 compiled with the [BK25] blind delegation from OSP and honest Alice's circuit → a QPT prover in the KLVY compilation of the test with any blind classical delegation scheme satisfying Definition 38 and any polynomial-size public circuit for Alice; reason: the proofs (via Lemma 47) use only the security of Definition 38; Protocol 7 is the special case
--   - generalization: the X/Z Hamiltonian of Protocol 1 produced by Lemma 37 for the instance → any family of X/Z Hamiltonians H = 1 − E_{w∼D} Σ_{u∈Q(w)} π^w_u of polynomial size; reason: the statements concern only the form of H; the instance's Hamiltonian is a special case
--   - reading: Definition 38 security "for any circuit Q, QPT adversary and two strings x₀, x₁" → for every polynomial-size circuit family Q_λ and string sequences x₀(λ), x₁(λ) of polynomial length; correctness uniformly over x and the reference system; reason: asymptotic reading of a circuit family; fixed Q, x₀, x₁ are constant sequences
--   - reading: O(ε) (and O(√ε), O(δ^{1/4})) in a bound with + negl(λ) → C·ε with one absolute constant C chosen before everything else in the statement; reason: the constants of [MNZ24] are absolute
--   - reading: succeeds with probability 1 − δ in protocols 2 and 5 → δ(λ) = max(0, 1 − success in Protocol 2, 1 − success in Protocol 5); reason: one δ for both
--   - encoding: QPT provers, PPT verifiers, interactive protocols, measurements and classical messages → provers are `Server`s (message register, private register with arbitrary initial state, one Clifford+T circuit per move); verifiers are programs (coins, uniform samples, classical or quantum messages, measured replies) or canonical verifiers run by one multi-stack machine; communication counts message and reply lengths; reason: standard equivalent model of quantum interactive protocols with deferred measurement; polynomial overhead only
-- source:
--   Bartusek, Liu, Malavolta, A Modular Approach to Succinct Arguments for QMA, arXiv:2606.10408v1, Lemma 53, p. 51

import Mathlib
import Definitions.hex_cb.hex_1b.Def_ModularQMA_KLVY

set_option autoImplicit false

open Matrix
open scoped ComplexOrder
open QMAPerfectCompleteness.Main
open QAlgorithms.Complexity (Str PromiseProblem PolyTimeComputable)

namespace ModularQMA

/-- **Lemma 53** (p. 51). There is an absolute constant `C` such that: if a QPT prover succeeds
in the compiled Pauli braiding and mixed-versus-pure tests (Protocols 2, 5) with probability
`1 − δ` and in the compiled Hamiltonian test (Protocol 6) with probability `p_H`, for the
Hamiltonian `H` of Protocol 1, then there is a state `ρ` with
`Tr[ρH] ≤ (1 − p_H) + C·δ^{1/4} + negl(λ)` (corrected from `negl(n)`). -/
theorem lemma_53 : ∃ C : ℝ, ∀ Pi : BDScheme, Pi.IsBlindDelegation →
    ∀ Q : ℕ → QCirc, PolyBound (fun lam => (Q lam).size) →
    ∀ h : ℕ → XZHam, PolyBound (fun lam => (h lam).n + (h lam).dCoins) →
    ∀ S : ℕ → Server, IsQPTServer S →
      ∃ μ : ℕ → ℝ, Negligible μ ∧ ∀ lam,
        let δ := max 0 (max (1 - compiledSucc Pi lam (Q lam) (braidTest (h lam).n) (S lam))
          (1 - compiledSucc Pi lam (Q lam) (mixedPureTest (h lam)) (S lam)))
        let pH := compiledSucc Pi lam (Q lam) (hamTest (h lam)) (S lam)
        ∃ ρ : Matrix (Basis (h lam).n) (Basis (h lam).n) ℂ, IsDensity ρ ∧
          (((h lam).H * ρ).trace).re ≤ (1 - pH) + C * δ ^ (1 / 4 : ℝ) + μ lam := by sorry

end ModularQMA
