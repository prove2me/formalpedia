-- Prove2me | Theorems.hex_cd.hex_a2.Thm_QMACollapse_lemma_5_5
-- name    : QMACollapse.lemma_5_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:54:23.183661+00:00
-- url     : https://prove2.me/theorems/cda21a6e-c278-5cdb-8f2c-95bb62e17b60
-- title:
--   Lemma 5.5: quantum-succinct, history-independent blind delegation from one-way functions, with round complexity poly(λ, δ)
-- statement:
--   Assuming quantum-secure one-way functions, for any polynomial-size quantum circuit $Q$ there is a quantum-succinct and history-independent (Definition 5.1) blind delegation protocol (Definition 5.4) for $Q$, whose round complexity is bounded by $\mathrm{poly}(\lambda,\delta)$, $\delta$ the T-depth of $Q$, for one fixed polynomial.
--
--   Differences from the source:
--   - generalization: for any polynomial-size quantum circuit Q there exists a blind delegation protocol for Q → one efficient scheme taking the code of Q as public input that is a blind delegation protocol for every polynomial-size circuit family; reason: implies the per-circuit statement; the paper's construction is uniform in Q
--   - reading: a polynomial-size quantum circuit Q : XB → O and its T-depth δ → a polynomial-size Clifford+T circuit on X, B and ancillas with output wires O; δ its ASAP T-depth; reason: T-depth is defined for Clifford+T circuits; the proof uses a Clifford+T realization
--   - reading: round complexity poly(λ, δ) → ≤ C(λ + δ + 2)^k with C, k fixed before the assumption and every Q; reason: one polynomial independent of Q
--   - reading: correctness error negl(λ) → one negligible function for all inputs x, references R and states ρ_{BR}; reason: Definition 5.4 bounds the trace distance for every input state
--   - encoding: Definition 5.1's fixed poly(λ) bounds → seed length and preparation size ≤ p(λ) on instances of polynomially bounded length for large λ; description time ≤ (|x| + 1)p(λ); reason: instance sizes are polynomially bounded in λ (§2)
--   - encoding: QPT parties, measurements, classical computation and messages → circuits over {H, CNOT, T} in the Watrous interaction model with deferred measurement; classical messages are messages the receiver decoheres; communication = 2 · rounds · message-register size; reason: standard equivalent model of quantum interactive protocols; polynomial overhead only
-- source:
--   Bartusek, Malavolta, Succinct Arguments for QMA from Collapsing Hash Functions, arXiv:2609.35633v1, Lemma 5.5, p. 21

import Mathlib
import Definitions.hex_d7.hex_d2.Def_QMACollapse_Crypto
import Definitions.hex_27.hex_4b.Def_QMACollapse_BlindDelegation

set_option autoImplicit false

open Matrix
open scoped ComplexOrder
open QMAPerfectCompleteness.Main
open QAlgorithms.Complexity (Str PromiseProblem)

namespace QMACollapse

/-- **Lemma 5.5** (p. 21; the formal Theorem 1.3). Assuming quantum-secure one-way functions, there
is a blind delegation protocol (Definition 5.4) that is quantum-succinct and history-independent
(Definition 5.1), for every polynomial-size quantum circuit `Q` (given as public input), with
round complexity at most `poly(λ, δ)`, `δ` the T-depth of `Q`, for one fixed polynomial. -/
theorem lemma_5_5 : ∃ C k : ℕ, OWFExists →
    ∃ S : BDScheme, S.IsEfficient ∧ IsSHI S.K ∧ S.RoundsWithin C k ∧
      ∀ Q : ℕ → QCirc, IsPolySizeCirc Q → S.IsBlindDelegationFor Q := by sorry

end QMACollapse
