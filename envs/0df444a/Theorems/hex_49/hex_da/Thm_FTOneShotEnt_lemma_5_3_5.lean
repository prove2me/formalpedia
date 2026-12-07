-- Prove2me | Theorems.hex_49.hex_da.Thm_FTOneShotEnt_lemma_5_3_5
-- name    : FTOneShotEnt.lemma_5_3_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:24:24.86414+00:00
-- url     : https://prove2.me/theorems/49dab2fe-508a-5471-921b-985861537f8d
-- title:
--   Lemma 5.3.5 — geometry change for $G'$-local circuits (corrected: $\max\{\chi'(G'),1\}$)
-- statement:
--   Let $G'$ and $G$ be graphs on a common vertex set such that $G'$ $\Delta$-reduces to $G$, let $\chi=\max\{\chi'(G'),1\}$, and let $C'$ be a $G'$-local circuit of depth $D'$. Then there is a $G$-local circuit $C$ such that
--
--   1. $C$ has the same action as $C'$;
--   2. $\operatorname{depth}(C)=(\chi(2\Delta+1)+1)D'$;
--   3. $C$ is obtained from $C'$ by first applying the moves of Lemma 5.3.1 (iii), then a depth-$2\Delta$ inflation move and a depth-$(2\Delta+1)$ substitution move.
--
--   A circuit local on one geometry can be recompiled to another geometry with a constant-factor depth overhead, through moves that preserve local stochastic Pauli noise.
--
--   Differences from the source:
--   - correction: χ′ = χ′(G′) in depth (χ′(2Δ+1)+1)D′ → χ = max{χ′(G′), 1}; reason: for χ′(G′) = 0 the printed depth D′ leaves no room for single-qubit unitaries (same counterexample as Lemma 5.3.1, DISPROOF.md)
--   - correction: rectangles with t ∈ [D] → t ≥ 0 allowed; reason: needed by the moves of Lemma 5.3.1 (iii) (DISPROOF.md)
--   - reading: depth-Δ substitution move → rectangles of depth at most Δ; reason: as in Lemma 5.2.5
--   - reading: G-local: every two-qubit operation acts on an edge → every two-qubit unitary gate acts on an edge, and every classically controlled gate acts on at most two neighbouring qubits or applies, for every record, a tensor product of single-qubit operators; reason: classically controlled Paulis of any weight are single-qubit operations conditioned on classical data; a classically controlled multi-qubit unitary is otherwise a multi-qubit operation
--   - encoding: circuits over a valid set of instruments and classically controlled channels (Definitions 2.2.1-2.2.3) → layers of identities, |0⟩-preparations, labelled computational-basis measurements, one-/two-qubit unitaries and classically controlled unitaries on a partition of the qubits; reason: these are the operations of every circuit in the paper (Sections 2.1, 3, 4.1, 5.1); measurement labels keep classical control intact under layer shifts
--   - reading: F ▷◁ C = F' ▷◁ C' (equality of noisy executions) → equality of the CPTP maps on all qubits, measurement record discarded (measured qubits keep |x⟩); reason: the proofs compare circuit actions ignoring the classical outcomes (p. 45) and Definition 4.1.1 compares CPTP maps
--   - encoding: 1-indexed layers and wires → 0-indexed layers and wires (wire w is the paper's wire w+1); reason: relabelling only
-- source:
--   arXiv:2604.05870v1, Lemma 5.3.5, p. 54

import Mathlib
import Definitions.hex_84.hex_2d.Def_FTOneShotEnt_Circuits
import Definitions.hex_e0.hex_76.Def_FTOneShotEnt_Noise
import Definitions.hex_fa.hex_9d.Def_FTOneShotEnt_Moves
open MeasureTheory

namespace FTOneShotEnt

/-- Lemma 5.3.5 (arXiv:2604.05870v1, p. 54), geometry change, with `χ = max{χ'(G'), 1}`: if `G'`
`Δ`-reduces to `G` and `C'` is a `G'`-local circuit of depth `D'`, there is a `G`-local circuit `C`
with (i) the same action as `C'`, (ii) `depth(C) = (χ(2Δ+1) + 1) D'`, and (iii) `C` is obtained
from `C'` by the moves of Lemma 5.3.1 (iii) followed by a depth-`2Δ` inflation move and a
depth-`(2Δ+1)` substitution move, through well-formed intermediate circuits. -/
theorem lemma_5_3_5 {V : Type*} [Fintype V] [DecidableEq V] (G' G : SimpleGraph V) (Δ : ℕ)
    (hred : DeltaReduces G' G Δ) (C' : Circuit V) (hC' : C'.WellFormed) (hloc : C'.IsGLocal G') :
    let χ := max (edgeChromaticNumber G') 1
    ∃ C : Circuit V, C.WellFormed ∧ C.IsGLocal G ∧ C.channel = C'.channel ∧
      C.depth = (χ * (2 * Δ + 1) + 1) * C'.depth ∧
      ∃ C₁ C₂ C₃ C₄ C₅ C₆ : Circuit V, C₁.WellFormed ∧ C₂.WellFormed ∧ C₃.WellFormed ∧
        C₄.WellFormed ∧ C₅.WellFormed ∧ C₆.WellFormed ∧
        IsInflationMove 1 C' C₁ ∧ IsSubstitutionMove 2 C₁ C₂ ∧
        IsSubstitutionMove 2 C₂ C₃ ∧ IsInflationMove (χ - 1) C₃ C₄ ∧ IsSubstitutionMove χ C₄ C₅ ∧
        IsInflationMove (2 * Δ) C₅ C₆ ∧ IsSubstitutionMove (2 * Δ + 1) C₆ C := by sorry

end FTOneShotEnt
