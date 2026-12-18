-- Prove2me | Theorems.hex_cf.hex_c3.Thm_InfoCausalityGW_result_1
-- name    : InfoCausalityGW.result_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:40:15.352183+00:00
-- url     : https://prove2.me/theorems/cfc321f0-97d6-5f08-aadd-4f0e9e4c9928
-- title:
--   Result 1 — insufficiency of finite-length IC: GW_{n−1} ⊆ IC_n and post-quantum points
-- statement:
--   For all finite $n\ge2$ and any Bell scenario, $GW_{n-1}\subseteq IC_n$. Furthermore, for all finite $n\ge2$ there is a behaviour $P_{n+1}\in GW^{(n+1,2)}_{n-1}$ such that $P_{n+1}\in IC^{(n+1,2)}_n\setminus Q^{(n+1,2)}_c$ (5).
--
--   Differences from the source:
--   - encoding: a Bell scenario with inputs [m] and outputs [d] → arbitrary finite types IA, IB, OA, OB, each nonempty (Nonempty instances); reason: [m], [d] with m, d ≥ 1; a scenario without inputs or outputs has no measurements; only these empty degenerate scenarios are excluded
--   - reading: P ∈ IC_n: copies of P satisfy Eq. (2), Σ_s I(R_s : G_s) ≤ I(R, X, A : M'), independent uniform database → the correlated-input form (22) Σ_s I(R_s : G_s | R_{<s}) ≤ I(R, X, A : M') for every database law, general protocols; reason: Sec. IV: "by the IC inequality we will refer to Eq. (22)"; for independent entries it implies Eq. (2), so the Lean membership is the paper's (stronger) reading
--   - encoding: every (possibly probabilistic) protocol with message M a function of (R, X, A) and a noisy channel to M' ∈ [d'] → Protocol: independent finite mixtures of deterministic strategies for Alice and for Bob (with guesses), message m = enc(r, x, a) ∈ Fin d with x Alice's chronological record, channel W(m'|m); reason: by Kuhn's theorem (perfect recall) mixtures give exactly the laws of randomized local maps; a randomized encoder is absorbed into the channel; shared randomness is a resource, as on p. 2
--   - encoding: Q_c: tr(ρ A_{a|x} B_{b|y}) with a state ρ on one Hilbert space → a unit vector ψ in a complex Hilbert space H : Type, POVMs as positive operators summing to 1, commuting across parties; reason: a density operator is purified on H ⊗ ℓ² with the operators tensored by 1; same set
--   - encoding: Shannon entropies and mutual informations (base unspecified) → base-2 logarithms (published FuchsVdGraaf.entropy); reason: every inequality of the statement is homogeneous in the logarithm; same instances
--   - encoding: marginals pA(a|x), pB(b|y) → margA / margB: averages over the other party's input of the summed table; reason: equal to the marginals for non-signalling behaviours, the only ones the statement uses
--   - encoding: R_{<s} = (R_0, …, R_{s−1}) → prefixOf r s: the database vector with the entries of index ≥ s erased; reason: in bijection with (R_0, …, R_{s−1}); same entropies
--   - encoding: I(R_s : G_s) := I(R_s : G | S = s), S uniform and independent → each term computed in the law of Bob's question s; reason: the paper's definition; the law of S plays no role
-- source:
--   arXiv:2610.06604v1, Result 1, p. 3

import Mathlib
import Definitions.hex_cb.hex_da.Def_InfoCausalityGW_Ghostworld
import Definitions.hex_fc.hex_1a.Def_InfoCausalityGW_IC

namespace InfoCausalityGW

open scoped BigOperators
open Classical

/-- **Result 1** (Insufficiency of finite-length IC; arXiv:2610.06604v1, p. 3). For all finite
`n ≥ 2` and any Bell scenario, `GW_{n−1} ⊆ IC_n`. Furthermore, for all finite `n ≥ 2` there is a
behaviour `P_{n+1} ∈ GW^{(n+1,2)}_{n−1}` with `P_{n+1} ∈ IC^{(n+1,2)}_n \ Q^{(n+1,2)}_c` (5). -/
theorem result_1 :
    (∀ (IA IB OA OB : Type) [Fintype IA] [Fintype IB] [Fintype OA] [Fintype OB]
      [Nonempty IA] [Nonempty IB] [Nonempty OA] [Nonempty OB] (n : ℕ), 2 ≤ n →
        ∀ P ∈ (GW (n - 1) : Set (Behavior IA IB OA OB)), InIC n P) ∧
    (∀ n : ℕ, 2 ≤ n → ∃ P : Behavior (Fin (n + 1)) (Fin (n + 1)) (Fin 2) (Fin 2),
      P ∈ (GW (n - 1) : Set (Behavior (Fin (n + 1)) (Fin (n + 1)) (Fin 2) (Fin 2))) ∧
      InIC n P ∧ P ∉ QuantumCommuting) := by sorry

end InfoCausalityGW
