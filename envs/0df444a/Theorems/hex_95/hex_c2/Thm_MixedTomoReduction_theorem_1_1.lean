-- Prove2me | Theorems.hex_95.hex_c2.Thm_MixedTomoReduction_theorem_1_1
-- name    : MixedTomoReduction.theorem_1_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:41:23.139787+00:00
-- url     : https://prove2.me/theorems/95c24f4d-2716-52a1-8bab-37baa05f2453
-- title:
--   Efficiently generating random purifications
-- statement:
--   There are a fixed finite set of one- and two-qubit gates and a polynomial $p$ such that for all integers $n\ge1$, $d\ge1$ and $1\le r\le d$ there is a quantum channel $\Phi^{d,r}_{\mathrm{Purify}}$ from $(\mathbb C^d)^{\otimes n}$ to $(\mathbb C^d\otimes\mathbb C^r)^{\otimes n}$ with:
--
--   1. for every mixed state $\rho\in\mathbb C^{d\times d}$ of rank at most $r$ and every purification $|\rho_0\rangle\in\mathbb C^d\otimes\mathbb C^r$ of $\rho$,
--   $$\Phi^{d,r}_{\mathrm{Purify}}(\rho^{\otimes n})=\mathop{\mathbf E}_{|\rho\rangle}|\rho\rangle\langle\rho|^{\otimes n},$$
--   the expectation over the uniformly random purification $|\rho\rangle=(I\otimes U)|\rho_0\rangle$, $U$ Haar on $U(r)$;
--   2. for every $\delta\in(0,1)$, $\Phi^{d,r}_{\mathrm{Purify}}$ is implemented to error $\delta$ in diamond distance by a circuit over the gate set with at most $p(n,\lceil\log_2 d\rceil,\lceil\log_2\lceil1/\delta\rceil\rceil)$ gates.
--
--   This is the tool of [TWZ25] on which the whole reduction rests: mixed copies are turned into consistent purified copies at polynomial cost.
--
--   **Formalization Note** The channel property is the published predicate `MixedCloning.Optimal.IsRPC`, whose first clause (existence without the efficiency clause) is the proved platform theorem `MixedCloning.Optimal.rpc_exists`. The circuit acts on $n\lceil\log_2 d\rceil$ input qubits and $|0\rangle$ ancillas; its output is read on the first $n\lceil\log_2(dr)\rceil$ wires.
--
--   Differences from the source:
--   - generalization: a rank-r mixed state ρ → every state of rank at most r and every purification in ℂᵈ ⊗ ℂʳ; reason: IsRPC states the property for rank ≤ r; rank exactly r is a special case
--   - reading: r ≤ d integers → 1 ≤ r ≤ d; reason: a rank-r state needs r ≥ 1; for r = 0 no channel into the zero space exists
--   - reading: implemented to δ error in diamond distance in time poly(n, log d, log(1/δ)) → a fixed finite set of unitary one- and two-qubit gates and a polynomial p chosen before n, d, r, δ; a circuit on n⌈log₂ d⌉ qubits plus |0⟩ ancillas with at most p(n, ⌈log₂ d⌉, ⌈log₂⌈1/δ⌉⌉) gates whose channel is δ-close in diamond norm (ancilla of the input dimension); reason: the paper fixes no gate set; footnote 2 counts one- and two-qubit gates on ⌈log₂ d⌉ qubits per copy
-- source:
--   Pelecanos, Spilecki, Tang, Wright, Mixed state tomography reduces to pure state tomography, arXiv:2511.15806v1, p. 3, Theorem 1.1 (proof pp. 22–23)

import Mathlib
import Definitions.hex_20.hex_db.Def_MixedTomoReduction_Circuits

open Matrix MeasureTheory MixedCloning.Optimal
open scoped Matrix ComplexConjugate ComplexOrder

namespace MixedTomoReduction

/-- Theorem 1.1 (p. 3): the random purification channel exists and can be implemented to
`δ` error in diamond distance with `poly(n, log d, log(1/δ))` gates.
Pelecanos, Spilecki, Tang, Wright, arXiv:2511.15806v1. -/
theorem theorem_1_1 :
    ∃ S : Set QAlgorithms.Gate, IsFiniteQubitGateSet S ∧ ∃ p : MvPolynomial (Fin 3) ℕ,
      ∀ n d r : ℕ, 1 ≤ n → 1 ≤ d → 1 ≤ r → r ≤ d →
        ∃ Φ : QAlgorithms.Superop (Word (Fin d) n) (Word (Fin d × Fin r) n),
          IsRPC d r n Φ ∧
          ∀ δ : ℝ, 0 < δ → δ < 1 →
            ∃ C : ChannelCircuit S d r n,
              C.circ.size ≤ MvPolynomial.eval ![n, Nat.clog 2 d, Nat.clog 2 ⌈1 / δ⌉₊] p ∧
              DiamondClose Φ C.channel δ := by sorry

end MixedTomoReduction
