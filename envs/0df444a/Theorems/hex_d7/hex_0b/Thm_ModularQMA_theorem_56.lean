-- Prove2me | Theorems.hex_d7.hex_0b.Thm_ModularQMA_theorem_56
-- name    : ModularQMA.theorem_56
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:26:53.834379+00:00
-- url     : https://prove2.me/theorems/d70bad7f-68c6-5aaf-afbc-f85d8b041c9f
-- title:
--   Theorem 56: succinct classical verification of quantum sampling with inverse-polynomial soundness from LWE
-- statement:
--   Assuming LWE (decisional LWE with Gaussian error in the regime of quantum FHE is hard for non-uniform QPT distinguishers), there exist an absolute constant $C$, a fixed polynomial $p$ and one protocol $\langle P(1^\lambda,|Q|,\varepsilon),V(1^\lambda,|Q|,\varepsilon)\rangle$ satisfying Definition 6 for every polynomial-size sampling circuit family $Q$: PPT verifier and QPT honest prover; completeness (TV distance $\mathrm{negl}(\lambda)$ from $Q_\lambda$'s output); soundness (for every $\varepsilon=1/\mathrm{poly}$ and QPT adversary there is $p(\lambda)\in[0,1]$ such that every QPT distinguisher tells $Z[Q,p]$ from the verifier's output with advantage $\le C\varepsilon+\mathrm{negl}(\lambda)$); succinctness (communication $\le p(\lambda+1/\varepsilon)$, verifier run-time $\le(|Q|+1)p(\lambda+1/\varepsilon)$).
--
--   Differences from the source:
--   - reading: assuming LWE (not defined in the paper) → for dimension λ, some modulus q(λ) ≤ 2^{poly(λ)} and Gaussian parameter σ(λ) ≥ 2√λ with superpolynomial q/σ, decisional LWE with any polynomial number of samples is hard for non-uniform QPT distinguishers; reason: the regime of the quantum FHE behind [CLLW22]
--   - reading: the (potentially succinct) description |Q| of a polynomial-size quantum circuit → the explicit circuit description (qubits, gates, output wires); one protocol for all circuits; reason: the explicit description is the general case of a description
--   - reading: soundness ≤ O(ε) → ≤ C·ε(λ) + negl(λ), C absolute and chosen with the protocol, the negligible function per distinguisher; reason: asymptotic reading of O(ε)
--   - encoding: run-time ≤ |Q|·p(λ, 1/ε) → ≤ (|Q| + 1)·p(λ + 1/ε) with p univariate; reason: the + 1 only matters for an empty description; bivariate and univariate polynomials bound each other
--   - encoding: ε = 1/poly(λ) given to the parties → ε(λ) = 1/q(λ) for a polynomial q ≥ 1; the parties receive k = q(λ) (in unary for machines); reason: same parameter regime
--   - encoding: QPT provers, PPT verifiers, interactive protocols, measurements and classical messages → provers are `Server`s (message register, private register with arbitrary initial state, one Clifford+T circuit per move); verifiers are programs (coins, uniform samples, classical or quantum messages, measured replies) or canonical verifiers run by one multi-stack machine; communication counts message and reply lengths; reason: standard equivalent model of quantum interactive protocols with deferred measurement; polynomial overhead only
-- source:
--   Bartusek, Liu, Malavolta, A Modular Approach to Succinct Arguments for QMA, arXiv:2606.10408v1, Theorem 56, p. 52

import Mathlib
import Definitions.hex_e8.hex_99.Def_ModularQMA_Arguments

set_option autoImplicit false

open Matrix
open scoped ComplexOrder
open QMAPerfectCompleteness.Main
open QAlgorithms.Complexity (Str PromiseProblem PolyTimeComputable)

namespace ModularQMA

/-- **Theorem 56** (p. 52). Assuming LWE, there exists succinct classical verification of quantum
sampling with inverse-polynomial soundness (Definition 6): one protocol for every
polynomial-size sampling circuit family, with an absolute constant `C` in the `O(ε)` soundness
bound and a fixed polynomial `p` bounding communication by `p(λ + 1/ε)` and the verifier's
run-time by `(|Q| + 1)·p(λ + 1/ε)`. -/
theorem theorem_56 : LWEAssumption →
    ∃ (C : ℝ) (p : Polynomial ℕ) (Pr : SampProtocol), Pr.IsSuccinctSampVerif C p := by sorry

end ModularQMA
