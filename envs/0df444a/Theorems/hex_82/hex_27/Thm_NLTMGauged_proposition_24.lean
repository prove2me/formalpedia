-- Prove2me | Theorems.hex_82.hex_27.Thm_NLTMGauged_proposition_24
-- name    : NLTMGauged.proposition_24
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:26:00.099089+00:00
-- url     : https://prove2.me/theorems/8227a0e1-cd55-50fc-943a-5602f7b7118b
-- title:
--   Proposition 24 — classical energy witness: a depth-≤D qubit-stabilizer preparation compresses to one on ≤ N2^D input qubits with no greater energy
-- statement:
--   Let $H$ be a Hamiltonian on $N$ qubits, and let $\rho$ be obtained from a pure binary stabilizer state on an arbitrary finite qubit system by a circuit of depth at most $D$ (gates on at most two qubits, disjoint within a layer) and discarding all but $N$ outputs. There exists a state with energy at most $\mathrm{Tr}(H\rho)$ prepared at depth at most $D$ from a pure binary stabilizer state on at most $N2^D$ qubits, followed by discarding outputs. The same holds when $\rho$ is a finite mixture of such preparations with branch depths at most $D$: one pure binary stabilizer branch on at most $N2^D$ qubits, of depth at most $D$, has energy at most $\mathrm{Tr}(H\rho)$.
--
--   Differences from the source:
--   - generalization: ρ obtained by a depth-D circuit → ρ obtained by a circuit of depth at most D; reason: a depth-D circuit is a special case
--   - encoding: Hamiltonian H; energy Tr(Hρ) → Hermitian matrix H; Re Tr(Hρ); reason: Tr(Hρ) is real
--   - generalization: the proposition's single-branch statement → a second conjunct for every finite mixture (Preparation at d_max = 2) with branch depths ≤ D; reason: the sentence after the proposition ('Proposition 24 apply to every finite mixture of such preparations with branch depths at most D', p. 35) states it; the single-branch statement is kept as the first conjunct
-- source:
--   Wei, Han, Li, Liu, NLTM Hamiltonians from gauged sheaf quantum locally testable codes, arXiv:2609.40220v1, Proposition 24, p. 35

import Mathlib
import Definitions.hex_e4.hex_c1.Def_NLTMGauged_Circuit

open Matrix

namespace NLTMGauged

/-- **Proposition 24** (classical energy witness, arXiv:2609.40220v1, p. 35). Let `H` be a
Hamiltonian (Hermitian operator) on `N` qubits, and let `ρ` be obtained from a pure binary
stabilizer state on an arbitrary finite qubit system by a circuit of depth at most `D` and
discarding all but `N` outputs (a branch of Eq. (3) at `dmax = 2`). There exists a state with
energy at most `Tr(Hρ)` prepared at depth at most `D` from a pure binary stabilizer state on at
most `N 2^D` qubits, followed by discarding outputs. The same holds for every finite mixture of
such preparations with branch depths at most `D` (the remark after the proposition, p. 35). -/
theorem proposition_24 (N D : ℕ) (H : QOp (Fin N)) (hH : H.IsHermitian) :
    (∀ b : Branch (Fin N) 2, b.V.depth ≤ D →
      ∃ b' : Branch (Fin N) 2, b'.M ≤ N * 2 ^ D ∧ b'.V.depth ≤ D ∧
        (H * b'.state).trace.re ≤ (H * b.state).trace.re) ∧
    (∀ P : Preparation (Fin N) 2, (∀ j, (P.branch j).V.depth ≤ D) →
      ∃ b' : Branch (Fin N) 2, b'.M ≤ N * 2 ^ D ∧ b'.V.depth ≤ D ∧
        (H * b'.state).trace.re ≤ (H * P.state).trace.re) := by sorry

end NLTMGauged
