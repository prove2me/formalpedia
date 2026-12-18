-- Prove2me | Theorems.hex_ca.hex_61.Thm_InfoCausalityGW_corollary_2
-- name    : InfoCausalityGW.corollary_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:39:40.602404+00:00
-- url     : https://prove2.me/theorems/ca610b87-5684-581f-83c5-3092e9b28d07
-- title:
--   Corollary 2 — single-copy IC on S(3,2) and P_{1/5} ∉ Q_c
-- statement:
--   The set $S(3,2)=\operatorname{conv}(L(3,2)\cup\{P_{1/5}\})$, restricted to using a single copy of the behaviour, satisfies information causality: every $P\in S(3,2)$ satisfies single-copy IC for every database length. Furthermore, $P_{1/5}\notin Q_c(3,2)$.
--
--   Differences from the source:
--   - reading: single-copy information causality → SatisfiesIC n (fun _ : Fin 1 => P) for every n: general single-copy protocols, correlated-input inequality (22), right side I(R, X, A : M'); reason: Sec. V works with the correlated-input inequality and "any single-copy protocol"; it implies the single-copy form of Eq. (2)
--   - encoding: every (possibly probabilistic) protocol with message M a function of (R, X, A) and a noisy channel to M' ∈ [d'] → Protocol: independent finite mixtures of deterministic strategies for Alice and for Bob (with guesses), message m = enc(r, x, a) ∈ Fin d with x Alice's chronological record, channel W(m'|m); reason: by Kuhn's theorem (perfect recall) mixtures give exactly the laws of randomized local maps; a randomized encoder is absorbed into the channel; shared randomness is a resource, as on p. 2
--   - encoding: Q_c: tr(ρ A_{a|x} B_{b|y}) with a state ρ on one Hilbert space → a unit vector ψ in a complex Hilbert space H : Type, POVMs as positive operators summing to 1, commuting across parties; reason: a density operator is purified on H ⊗ ℓ² with the operators tensored by 1; same set
--   - encoding: Shannon entropies and mutual informations (base unspecified) → base-2 logarithms (published FuchsVdGraaf.entropy); reason: every inequality of the statement is homogeneous in the logarithm; same instances
--   - encoding: R_{<s} = (R_0, …, R_{s−1}) → prefixOf r s: the database vector with the entries of index ≥ s erased; reason: in bijection with (R_0, …, R_{s−1}); same entropies
--   - encoding: I(R_s : G_s) := I(R_s : G | S = s), S uniform and independent → each term computed in the law of Bob's question s; reason: the paper's definition; the law of S plays no role
-- source:
--   arXiv:2610.06604v1, Corollary 2, p. 10

import Mathlib
import Definitions.hex_fc.hex_1a.Def_InfoCausalityGW_IC
import Definitions.hex_e2.hex_c0.Def_InfoCausalityGW_Examples

namespace InfoCausalityGW

open scoped BigOperators
open Classical

/-- **Corollary 2** (arXiv:2610.06604v1, p. 10). The set `S(3,2) = conv(L(3,2) ∪ {P_{1/5}})`,
restricted to using a single copy of the behaviour, satisfies information causality (every
database length, every single-copy protocol). Furthermore, `P_{1/5} ∉ Q_c(3,2)`. -/
theorem corollary_2 :
    (∀ P ∈ S32, ∀ n : ℕ, SatisfiesIC n (fun _ : Fin 1 => P)) ∧ Pstar ∉ QuantumCommuting := by sorry

end InfoCausalityGW
