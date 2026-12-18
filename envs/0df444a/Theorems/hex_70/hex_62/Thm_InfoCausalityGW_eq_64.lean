-- Prove2me | Theorems.hex_70.hex_62.Thm_InfoCausalityGW_eq_64
-- name    : InfoCausalityGW.eq_64
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:39:35.984108+00:00
-- url     : https://prove2.me/theorems/7062403c-cc75-50d2-8cb3-b7526c9ea816
-- title:
--   Eq. (64) — P_λ ∈ IC_∞ \ Q_c for 0 < λ ≤ 21 − 12√3
-- statement:
--   For $0<\lambda\le21-12\sqrt3$, the behaviour $P_\lambda$ of (54) satisfies $P_\lambda\in IC_\infty(3,2)\setminus Q_c(3,2)$: any number of independent copies satisfy information causality for every database length and every protocol, and $P_\lambda\notin Q_c$.
--
--   Differences from the source:
--   - reading: P ∈ IC_n: copies of P satisfy Eq. (2), Σ_s I(R_s : G_s) ≤ I(R, X, A : M'), independent uniform database → the correlated-input form (22) Σ_s I(R_s : G_s | R_{<s}) ≤ I(R, X, A : M') for every database law, general protocols; reason: Sec. IV: "by the IC inequality we will refer to Eq. (22)"; for independent entries it implies Eq. (2), so the Lean membership is the paper's (stronger) reading
--   - encoding: every (possibly probabilistic) protocol with message M a function of (R, X, A) and a noisy channel to M' ∈ [d'] → Protocol: independent finite mixtures of deterministic strategies for Alice and for Bob (with guesses), message m = enc(r, x, a) ∈ Fin d with x Alice's chronological record, channel W(m'|m); reason: by Kuhn's theorem (perfect recall) mixtures give exactly the laws of randomized local maps; a randomized encoder is absorbed into the channel; shared randomness is a resource, as on p. 2
--   - encoding: Q_c: tr(ρ A_{a|x} B_{b|y}) with a state ρ on one Hilbert space → a unit vector ψ in a complex Hilbert space H : Type, POVMs as positive operators summing to 1, commuting across parties; reason: a density operator is purified on H ⊗ ℓ² with the operators tensored by 1; same set
--   - encoding: Shannon entropies and mutual informations (base unspecified) → base-2 logarithms (published FuchsVdGraaf.entropy); reason: every inequality of the statement is homogeneous in the logarithm; same instances
--   - encoding: R_{<s} = (R_0, …, R_{s−1}) → prefixOf r s: the database vector with the entries of index ≥ s erased; reason: in bijection with (R_0, …, R_{s−1}); same entropies
--   - encoding: I(R_s : G_s) := I(R_s : G | S = s), S uniform and independent → each term computed in the law of Bob's question s; reason: the paper's definition; the law of S plays no role
-- source:
--   arXiv:2610.06604v1, Eq. (64), p. 11

import Mathlib
import Definitions.hex_fc.hex_1a.Def_InfoCausalityGW_IC
import Definitions.hex_e2.hex_c0.Def_InfoCausalityGW_Examples

namespace InfoCausalityGW

open scoped BigOperators
open Classical

/-- **Eq. (64)** (arXiv:2610.06604v1, p. 11): for `0 < λ ≤ 21 − 12√3`, `P_λ ∈ IC_∞(3,2) \ Q_c(3,2)`
(any number of copies, every database length, every protocol). -/
theorem eq_64 (lam : ℝ) (h0 : 0 < lam) (h1 : lam ≤ 21 - 12 * Real.sqrt 3) :
    (∀ n : ℕ, InIC n (Plam lam)) ∧ Plam lam ∉ QuantumCommuting := by sorry

end InfoCausalityGW
