-- Prove2me | Theorems.hex_66.hex_87.Thm_FermionicQC_superfast_graph_simulation
-- name    : FermionicQC.superfast_graph_simulation
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:02:05.308762+00:00
-- url     : https://prove2.me/theorems/6687fa17-5ab2-5b6e-955f-b56aeb21a4f5
-- title:
--   Sec. 8, constant-cost simulation on a graph (p. 14) — Constant-cost simulation of nearest-neighbour fermionic gates on a bounded-degree graph
-- statement:
--   There is a function $g:\mathbb N\to\mathbb N$ such that for every $d$, every connected graph $\Gamma$ on $m$ vertices with all degrees $\le d$, every orientation and every choice of vertex-wise edge orders, there is a unitary $J$ from the even sector $H_0$ onto the code subspace $L$ of (35)-(36) such that: (i) for every vertex $k$ and parity-preserving one-LFM operator $U$, some $V$ acting only on the qubits of the edges at $k$ satisfies $JU\{k\}|_{H_0}=VJ$, and $V$ is a product of at most $g(d)$ one- and two-qubit gates when $U$ is unitary; (ii) for every edge $(j,k)$, $|S_{jk}|\le2d-1$, and for every parity-preserving two-LFM operator $U$, $\nu_{jk}(U)$ acts only on $S_{jk}$, $JU\{j,k\}|_{H_0}=\nu_{jk}(U)J$, and $\nu_{jk}(U)$ is a product of at most $g(d)$ one- and two-qubit gates when $U$ is unitary. Gate counts are up to an overall phase factor. One-qubit gates are arbitrary one-qubit unitaries, two-qubit gates are CNOTs.
--
--   Differences from the source:
--   - reading: 'represented by operators acting on O(d) qubits … a constant number of one-qubit and two-qubit gates' → support ≤ d (vertex) and ≤ 2d − 1 (edge) qubits; gate count ≤ g(d) for one g independent of the graph; reason: the paper derives the count from the support bound with d constant; ∃ g ∀ Γ makes the constant uniform
--   - generalization: O(d) qubits → the explicit bound 2d − 1 = |S_jk|; reason: explicit, implies O(d)
--   - encoding: H_0 identified with L → J an isometry with range L; U{j,k} restricted to H_0; reason: U{j,k} preserves H_0
--   - encoding: Γ = (M, E) connected, unoriented; orientation ε; vertex-wise edge orders → SimpleGraph (Fin m), G.Connected; ε : Fin m → Fin m → ℤ with IsOrientation; rk with IsEdgeOrder (injective ranks on neighbours); reason: every orientation and every linear order of incident edges is of this form
--   - reading: the representatives V and ν_jk(U) are realized by a constant number of gates → e^{iθ}V and e^{iθ}ν_jk(U) are products of at most g(d) gates for some phase θ; reason: unitary gates are considered up to overall phase factors (p. 5); without the phase the exact count fails for m = 1 (no edges, so no qubit gates, while U{0} = diag(e^{iφ}, 1) acts on H_0 as the scalar e^{iφ})
-- source:
--   arXiv:quant-ph/0003137v2, Sec. 8, constant-cost simulation on a graph (p. 14)

import Mathlib
import Definitions.hex_38.hex_9c.Def_FermiCap_Gaussian_Majorana
import Definitions.hex_6e.hex_7c.Def_FermionicQC_Fock
import Definitions.hex_42.hex_bf.Def_FermionicQC_Gates
import Definitions.hex_84.hex_96.Def_FermionicQC_Tilde
import Definitions.hex_23.hex_ae.Def_FermionicQC_EdgeCode

/-!
Bravyi, Kitaev, *Fermionic quantum computation*, arXiv:quant-ph/0003137v2, Sec. 8, constant-cost simulation on a graph (p. 14).
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators

namespace FermionicQC

open FermiCap.Gaussian

attribute [local instance] Classical.propDecidable

/-- **Sec. 8, constant-cost simulation on a graph** (pp. 13-16; goal). There is a function `g` such that for every
connected graph with all vertex degrees `≤ d`, every orientation and every choice of vertex-wise edge orders, the
even sector `H_0` is identified with the code subspace `L` of (35)-(36) by a unitary `J`, so that every one-LFM gate
`U{k}` is represented by an operator acting only on the (at most `d`) qubits of the edges at `k`, and every two-LFM
gate `U{j,k}` on an edge by `ν_jk(U)`, acting only on the at most `2d - 1` qubits of `S_jk`; when `U` is unitary
these representatives are, up to an overall phase factor (p. 5), products of at most `g(d)` one- and two-qubit
gates. -/
theorem superfast_graph_simulation :
    ∃ g : ℕ → ℕ, ∀ (d m : ℕ) (G : SimpleGraph (Fin m)) (hG : G.Connected) (ε : Fin m → Fin m → ℤ) (rk : Fin m → Fin m → ℕ)
      (hε : IsOrientation G ε) (hrk : IsEdgeOrder G rk), (∀ v, G.degree v ≤ d) →
      ∃ J : Matrix (G.edgeSet → Fin 2) (EvenIdx m) ℂ,
        Jᴴ * J = 1 ∧ (∀ ψ, ψ ∈ codeSpace G ε rk ↔ ∃ φ, ψ = J *ᵥ φ) ∧
        (∀ (k : Fin m) (U : Op 1), IsParityPreserving U →
          ∃ V : EOp G.edgeSet, IsSupportedOn V {e | k ∈ (e : Sym2 (Fin m))} ∧
            J * restrictEven (lfmApply U ![k]) = V * J ∧ (U ∈ unitary (Op 1) → ∃ θ : ℝ, IsGateProduct (Complex.exp (↑θ * Complex.I) • V) (g d))) ∧
        ∀ j k : Fin m, G.Adj j k → (edgesAt G j k).ncard ≤ 2 * d - 1 ∧
          ∀ U : Op 2, IsParityPreserving U →
            IsSupportedOn (nuMap G ε rk j k U) (edgesAt G j k) ∧
            J * restrictEven (lfmApply U ![j, k]) = nuMap G ε rk j k U * J ∧
            (U ∈ unitary (Op 2) →
              ∃ θ : ℝ, IsGateProduct (Complex.exp (↑θ * Complex.I) • nuMap G ε rk j k U) (g d)) := by sorry

end FermionicQC
