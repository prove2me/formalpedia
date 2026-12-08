-- Prove2me | Theorems.hex_cb.hex_cb.Thm_ModularQMA_lemma_50
-- name    : ModularQMA.lemma_50
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:28:00.1822+00:00
-- url     : https://prove2.me/theorems/cbcb082a-225d-580e-9f09-e500a6de1147
-- title:
--   Lemma 50: the compiled anticommutation test (Protocol 4) bounds the anti-commutator of Bob's observables (corrected: Magic Square parity check)
-- statement:
--   There is an absolute constant $C$ such that, for every blind delegation scheme satisfying Definition 38, polynomial-size public circuit for Alice, $n=\mathrm{poly}(\lambda)$, QPT prover as modeled in §6.4, $a,b\in\{0,1\}^n$ and Alice question $x$: if the prover succeeds with probability $1-\varepsilon$ in the generalized KLVY compiled anticommutation test (Protocol 4) with inputs $a,b$, then with Bob's observables $B_a=Z(a)$, $B_b=X(b)$ (Definition 27) there is a negligible $\eta$ (depending on the prover and on $x,a,b$) with $\|{B_a, B_b}\|^2_{\psi^x}\le C\varepsilon+\eta(\lambda)$.
--
--   Differences from the source:
--   - correction: Protocol 4 (p. 45): the verifier checks only the agreement of Bob's value with Alice's u_k, "for the k ∈ [3] such that u_k = j"; "Π_{i:a_i=1} v_i" → the verifier also checks the Magic Square parity of Alice's three answers (XOR 0 on a row, 1 on a column), uses the k with i_k = j, and reads products of answer bits as XOR (±1 outcomes); reason: Protocol 4 is "a version of the Mermin-Peres Magic Square game", whose verifier checks the row/column constraint; without it, answering a fixed table of 9 bits wins with probability 1 while Bob's observables are ±1 multiples of the identity, so Lemma 50 fails (DISPROOF.md); u_k = j compares an answer bit with a cell index (typo)
--   - generalization: a prover in Protocol 7, i.e. Protocol 1 compiled with the [BK25] blind delegation from OSP and honest Alice's circuit → a QPT prover in the KLVY compilation of the test with any blind classical delegation scheme satisfying Definition 38 and any polynomial-size public circuit for Alice; reason: the proofs (via Lemma 47) use only the security of Definition 38; Protocol 7 is the special case
--   - reading: Definition 38 security "for any circuit Q, QPT adversary and two strings x₀, x₁" → for every polynomial-size circuit family Q_λ and string sequences x₀(λ), x₁(λ) of polynomial length; correctness uniformly over x and the reference system; reason: asymptotic reading of a circuit family; fixed Q, x₀, x₁ are constant sequences
--   - reading: O(ε) (and O(√ε), O(δ^{1/4})) in a bound with + negl(λ) → C·ε with one absolute constant C chosen before everything else in the statement; reason: the constants of [MNZ24] are absolute
--   - reading: B_a, B_b: Bob's observables corresponding to the questions a, b → B_a = Z(a) = Σ_u (−1)^{u·a} P^Z_u and B_b = X(b) (Definition 27), Bob's measurements being the prover's move after the delegation phase; reason: Bob's answer to the question Z (resp. X) is compared through ⊕_{i:a_i=1} v_i (resp. b)
--   - reading: ‖·‖²_{ψ^x} → summed over the branches of the delegation phase, each with the observable of the prover's next move; reason: the number of delegation rounds may vary by branch
--   - encoding: QPT provers, PPT verifiers, interactive protocols, measurements and classical messages → provers are `Server`s (message register, private register with arbitrary initial state, one Clifford+T circuit per move); verifiers are programs (coins, uniform samples, classical or quantum messages, measured replies) or canonical verifiers run by one multi-stack machine; communication counts message and reply lengths; reason: standard equivalent model of quantum interactive protocols with deferred measurement; polynomial overhead only
-- source:
--   Bartusek, Liu, Malavolta, A Modular Approach to Succinct Arguments for QMA, arXiv:2606.10408v1, Lemma 50, p. 49

import Mathlib
import Definitions.hex_cb.hex_1b.Def_ModularQMA_KLVY

set_option autoImplicit false

open Matrix
open scoped ComplexOrder
open QMAPerfectCompleteness.Main
open QAlgorithms.Complexity (Str PromiseProblem PolyTimeComputable)

namespace ModularQMA

/-- **Lemma 50** (p. 49). There is an absolute constant `C` such that: if a QPT prover as modeled in
§6.4 succeeds with probability `1 − ε` in the generalized KLVY compiled anti-commutation test (Protocol 4) with inputs `a, b`
(blind delegation satisfying Definition 38), and `B_a = Z(a)`, `B_b = X(b)` are Bob's observables
for the questions `a, b` (Definition 27), then for any Alice question `x` there is a negligible
`η` (depending on the prover and on `x, a, b`) with `‖{B_a, B_b}‖²_{ψ^x} ≤ C·ε + η(λ)` (Definition 29, `ψ^x` the
post-measurement state). -/
theorem lemma_50 : ∃ C : ℝ, ∀ Pi : BDScheme, Pi.IsBlindDelegation →
    ∀ Q : ℕ → QCirc, PolyBound (fun lam => (Q lam).size) →
    ∀ n : ℕ → ℕ, PolyBound n → ∀ S : ℕ → Server, IsQPTServer S →
    ∀ (a b : (lam : ℕ) → Basis (n lam)) (x : ℕ → Str), PolyBound (fun lam => (x lam).length) →
      ∃ η : ℕ → ℝ, Negligible η ∧ ∀ lam,
        brNorm (postAlice Pi lam (Q lam) (x lam) (S lam)) (fun j =>
            pureObs (S lam) j (n lam) true (a lam) * pureObs (S lam) j (n lam) false (b lam) +
              pureObs (S lam) j (n lam) false (b lam) * pureObs (S lam) j (n lam) true (a lam)) ≤
          C * (1 - compiledSucc Pi lam (Q lam) (anticommTest (n lam) (a lam) (b lam)) (S lam)) + η lam := by sorry

end ModularQMA
