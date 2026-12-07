-- Prove2me | Theorems.hex_75.hex_24.Thm_FTOneShotEnt_theorem_4_5_2
-- name    : FTOneShotEnt.theorem_4_5_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:24:33.308996+00:00
-- url     : https://prove2.me/theorems/7524e23e-971c-5aba-a34f-f25164ee3db1
-- title:
--   Theorem 4.5.2 — robust implementation of circuits against local stochastic noise
-- statement:
--   There are constants $g\ge49$ and $p_*>0$ (and constants of the overhead bounds) such that the following holds. For $N\in\mathbb N$ and $\varepsilon>0$ let
--   $$p_0(N,\varepsilon)=\min\Big\{\frac{p_*}2,\ \frac{\varepsilon}{8gN}\Big\}.$$
--   Let $C$ be a circuit on $N$ qubits with $N_{\rm in}$ input and $N_{\rm out}$ output qubits composed of operations from the gate set $\{|0\rangle, H, S, T, \mathrm{CNOT}, \mathrm{id}, Z\text{-measurement}\}$, and let $S\ge|\mathrm{Loc}(C)|$. Then there is a circuit $C_{\rm FT}$ with the same numbers of input and output qubits that realizes $C$ except with probability $\varepsilon$ in the presence of local stochastic noise of any strength $p<p_0(N,\varepsilon)$, i.e. $\Pr[E\bowtie C_{\rm FT}\neq C]\le\varepsilon$, and
--   $$N(C_{\rm FT})=N(C)\cdot\Theta\big(\mathrm{poly}(\log1/\varepsilon,\log S)\big),\qquad\operatorname{depth}(C_{\rm FT})=\operatorname{depth}(C)\cdot\Theta\big(\mathrm{poly}(\log1/\varepsilon,\log S)\big).$$
--
--   Concatenated codes give implementations of circuits with physical (unencoded) input and output whose failure probability is controlled independently of the circuit size.
--
--   Differences from the source:
--   - reading: g ≥ 49 and p* > 0 (constants of the quoted construction [54] / earlier results) → existentially quantified at the front of the statement; reason: they are fixed constants of the construction, independent of every quantified variable
--   - reading: a certain universal gate set → {|0⟩-preparation, H, S, T, CNOT, identities, Z-measurement}, non-adaptive, preparations in the first layer and measurements in the last (Section 4.1 steps (ii)-(iv)); reason: the gate set of the [[7,1,3]] construction the proof specializes to (p. 28)
--   - reading: C realizes a sample z ∈ {0,1}^{N−N_out} and an N_out-qubit output → the classical sample is carried by output qubits (the measured qubits, left in |z⟩); C_FT must reproduce it on its output qubits; reason: Definition 4.1.1 compares CPTP maps; a classical output is a dephased qubit
--   - reading: local stochastic noise (Section 2.6) → random valid combs with Pr[F ⊆ supp E] ≤ p^|F|, probabilities as outer measures; reason: as printed, general (non-Pauli) noise
--   - reading: Θ(poly(log 1/ε, log S)) → between c·x^a and C·x^b with x = max{2, log₂(1/ε) + log₂ S}, constants c, C, a, b > 0 fixed before ε, C, S; reason: standing assumption 8 (log base 2, p. 37)
--   - encoding: N(C), N(C_FT) → |V| for C, N′ for C_FT on Fin N′; reason: the existential circuit may be put on the qubits Fin N′
--   - encoding: C_FT a circuit of the paper's model (locations: one- and two-qubit gates, preparations, measurements, Section 2.5) → well-formed C_FT whose classically controlled operations act on at most two qubits or apply a tensor product of single-qubit operators for every record; reason: the operations of a circuit in Section 2.5; a classically controlled Pauli or Clifford correction of the gadgets is such a product
--   - encoding: circuits over a valid set of instruments and classically controlled channels (Definitions 2.2.1-2.2.3) → layers of identities, |0⟩-preparations, labelled computational-basis measurements, one-/two-qubit unitaries and classically controlled unitaries on a partition of the qubits; reason: these are the operations of every circuit in the paper (Sections 2.1, 3, 4.1, 5.1); measurement labels keep classical control intact under layer shifts
-- source:
--   arXiv:2604.05870v1, Theorem 4.5.2, p. 37

import Mathlib
import Definitions.hex_84.hex_2d.Def_FTOneShotEnt_Circuits
import Definitions.hex_e0.hex_76.Def_FTOneShotEnt_Noise
import Definitions.hex_fa.hex_9d.Def_FTOneShotEnt_Moves
import Definitions.hex_40.hex_ec.Def_FTOneShotEnt_Outputs
open MeasureTheory

namespace FTOneShotEnt

/-- Theorem 4.5.2 (arXiv:2604.05870v1, p. 37): there are constants `g ≥ 49` and `p* > 0` (and
overhead constants) such that, with `p₀(N, ε) = min{p*/2, ε/(8gN)}`, for every `ε > 0`, every
circuit `C` on `N` qubits with quantum input and output over the gate set
`{|0⟩, H, S, T, CNOT, id, Z-measurement}` and every `S ≥ |Loc(C)|`, there is a circuit `C_FT` of one- and two-qubit
operations (classically controlled tensor products of single-qubit operators allowed) that
realizes `C` except with probability `ε` under local stochastic (comb) noise of any strength
`p < p₀(N, ε)`, with `N(C_FT) = N(C) Θ(poly(log 1/ε, log S))` and
`depth(C_FT) = depth(C) Θ(poly(log 1/ε, log S))`. -/
theorem theorem_4_5_2 :
    ∃ g pstar c₁ C₁ a b : ℝ, 49 ≤ g ∧ 0 < pstar ∧ 0 < c₁ ∧ 0 < C₁ ∧ 0 < a ∧ 0 < b ∧
      ∀ ε : ℝ, 0 < ε → ∀ {V : Type} [Fintype V] [DecidableEq V] {Nin Nout : ℕ}
        (C : IOCircuit V Nin Nout), C.circ.IsPrepUnitaryMeasureOver →
        ∀ S : ℕ, C.circ.numLoc ≤ S →
          ∃ (N' : ℕ) (CFT : IOCircuit (Fin N') Nin Nout), CFT.circ.WellFormed ∧ CFT.circ.HasFewQubitOps ∧
            (∀ p : ℝ, 0 ≤ p → p ≤ 1 → p < min (pstar / 2) (ε / (8 * g * Fintype.card V)) →
              ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
                (E : Ω → Comb CFT.circ), IsLocalStochasticComb μ E p →
                  μ {ω | combNoisyIO CFT (E ω) ≠ C.ioChannel} ≤ ENNReal.ofReal ε) ∧
            c₁ * Fintype.card V * polyArg ε S ^ a ≤ N' ∧
            (N' : ℝ) ≤ C₁ * Fintype.card V * polyArg ε S ^ b ∧
            c₁ * C.circ.depth * polyArg ε S ^ a ≤ CFT.circ.depth ∧
            (CFT.circ.depth : ℝ) ≤ C₁ * C.circ.depth * polyArg ε S ^ b := by sorry

end FTOneShotEnt
