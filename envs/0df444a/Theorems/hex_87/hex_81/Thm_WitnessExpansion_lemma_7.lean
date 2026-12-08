-- Prove2me | Theorems.hex_87.hex_81.Thm_WitnessExpansion_lemma_7
-- name    : WitnessExpansion.lemma_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:54:26.908681+00:00
-- url     : https://prove2.me/theorems/8781717d-2114-531c-86a6-82a121a6f1d8
-- title:
--   Lemma 7 — FLO fidelity of even-qubit GHZ states is $1/2$
-- statement:
--   For even $n\ge4$, $F_{\rm FLO}(|\mathrm{GHZ}_n\rangle)=\max_{|\varphi\rangle\in G_n}|\langle\varphi|\mathrm{GHZ}_n\rangle|^2=\frac12$ (F21), and the vacuum $|0^n\rangle$ attains the maximum.
--
--   Differences from the source:
--   - encoding: Majorana indices 1, …, 2n; n modes as n qubits → Fin (2n) (0-based) with the published FermiCap.Gaussian.majorana; basis Fin n → Fin 2; reason: index shift and relabelling
--   - encoding: max over pure Gaussian state vectors |φ⟩ ∈ G_n → IsGreatest of {|⟨φ|GHZ_n⟩|² | φ = U|0^n⟩, U ∈ M_n} at 1/2, plus |0^n⟩ ∈ G_n attaining it; reason: states the maximum and its attainment
-- source:
--   arXiv:2606.27105v1, Lemma 7, p. 55

import Mathlib
import Definitions.hex_1d.hex_33.Def_WitnessExpansion_Fermion

set_option autoImplicit false

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped ComplexOrder Kronecker

noncomputable section

namespace WitnessExpansion

open FermiCap.Gaussian


/-- **Lemma 7** (FLO fidelity of even-qubit GHZ states), arXiv:2606.27105v1, p. 55. For even
`n ≥ 4`, `F_FLO(|GHZ_n⟩) = max_{|φ⟩∈G_n} |⟨φ|GHZ_n⟩|² = 1/2` (F21), and the vacuum `|0^n⟩` attains
it. -/
theorem lemma_7 (n : ℕ) (hn : 4 ≤ n) (heven : Even n) :
    IsGreatest {x : ℝ | ∃ φ ∈ gaussVecs n, x = ‖star φ ⬝ᵥ ghzVec n‖ ^ 2} (1 / 2) ∧
    vac n ∈ gaussVecs n ∧ ‖star (vac n) ⬝ᵥ ghzVec n‖ ^ 2 = 1 / 2 := by sorry

end WitnessExpansion
