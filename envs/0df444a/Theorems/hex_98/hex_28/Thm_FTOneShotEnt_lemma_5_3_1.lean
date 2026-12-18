-- Prove2me | Theorems.hex_98.hex_28.Thm_FTOneShotEnt_lemma_5_3_1
-- name    : FTOneShotEnt.lemma_5_3_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:24:10.004424+00:00
-- url     : https://prove2.me/theorems/98280d93-d382-5d5c-ac67-900c74600776
-- title:
--   Lemma 5.3.1 — normal form of a $G$-local circuit (corrected: $t\in[D]$, $\max\{\chi',1\}$ colours, first-layer rectangles)
-- statement:
--   Let $G=(V,E)$ be a graph, $\chi=\max\{\chi'(G),1\}$, and $C$ a $G$-local circuit of depth $D$. Then there are a partition $E=E_1\cup\cdots\cup E_\chi$ given by a proper edge colouring and a $G$-local circuit
--   $$\tilde C=\big((\tilde C_{D,\chi}\circ\cdots\circ\tilde C_{D,1})\circ\tilde C^{\rm pm}_D\big)\circ\cdots\circ\big((\tilde C_{1,\chi}\circ\cdots\circ\tilde C_{1,1})\circ\tilde C^{\rm pm}_1\big)$$
--   of depth $(\chi+1)D$ with the same action as $C$, such that
--
--   1. for each $t\in[D]$, $\tilde C^{\rm pm}_t$ consists of single-qubit preparations, measurements and identities;
--   2. for each $t\in[D]$ and $\alpha\in[\chi]$, $\tilde C_{t,\alpha}$ is unitary and local on the edges $E_\alpha$;
--   3. $\tilde C$ is obtained from $C$ by a depth-1 inflation move, two substitution moves of depth 2, a depth-$(\chi-1)$ inflation move and a substitution move (of depth $\chi$).
--
--   This normal form separates preparation and measurement from the unitary part and colours the two-qubit gates, so that each colour class can be rerouted on another geometry (Lemma 5.3.5).
--
--   Differences from the source:
--   - correction: (i) for each t ∈ [D̃] → t ∈ [D]; reason: typo: the layers C̃^pm_t are indexed by t ∈ [D] in the display and in (ii)
--   - correction: χ′ = χ′(G) colour classes, depth (χ′+1)·D → χ = max{χ′(G), 1}; reason: for an edgeless G (χ′ = 0) the printed claim fails: a single H gate cannot be placed in a circuit whose layers are all preparation/measurement layers (DISPROOF.md); for χ′ ≥ 1 nothing changes
--   - correction: rectangles R(Ω,t,Δ) with t ∈ [D] (wires after layer t ≥ 1) → t ≥ 0 allowed (rectangle starting at the first layer); reason: with t ≥ 1 no move can touch the first layer, so (i) and (iii) contradict each other whenever the first layer of C contains a unitary (DISPROOF.md)
--   - reading: (iii) 'followed by a subcircuit substitution move' → a substitution move of depth (at most) χ; reason: the rectangles of Eq. (5.25) are id^{∘χ−1} ∘ C′_{2t}, of depth χ
--   - reading: depth-Δ substitution move → substitution in rectangles of depth at most Δ; reason: Δ := max_j Δ(R_j) in Lemma 5.2.5
--   - reading: unitary layers C̃_{t,α} → identities and classically controlled unitaries included; reason: adaptive Pauli layers count as unitary
--   - reading: G-local: every two-qubit operation acts on an edge → every two-qubit unitary gate acts on an edge, and every classically controlled gate acts on at most two neighbouring qubits or applies, for every record, a tensor product of single-qubit operators; reason: classically controlled Paulis of any weight are single-qubit operations conditioned on classical data; a classically controlled multi-qubit unitary is otherwise a multi-qubit operation
--   - encoding: circuits over a valid set of instruments and classically controlled channels (Definitions 2.2.1-2.2.3) → layers of identities, |0⟩-preparations, labelled computational-basis measurements, one-/two-qubit unitaries and classically controlled unitaries on a partition of the qubits; reason: these are the operations of every circuit in the paper (Sections 2.1, 3, 4.1, 5.1); measurement labels keep classical control intact under layer shifts
--   - reading: F ▷◁ C = F' ▷◁ C' (equality of noisy executions) → equality of the CPTP maps on all qubits, measurement record discarded (measured qubits keep |x⟩); reason: the proofs compare circuit actions ignoring the classical outcomes (p. 45) and Definition 4.1.1 compares CPTP maps
--   - encoding: 1-indexed layers and wires → 0-indexed layers and wires (wire w is the paper's wire w+1); reason: relabelling only
-- source:
--   arXiv:2604.05870v1, Lemma 5.3.1, p. 51

import Mathlib
import Definitions.hex_84.hex_2d.Def_FTOneShotEnt_Circuits
import Definitions.hex_e0.hex_76.Def_FTOneShotEnt_Noise
import Definitions.hex_fa.hex_9d.Def_FTOneShotEnt_Moves
open MeasureTheory

namespace FTOneShotEnt

/-- Lemma 5.3.1 (arXiv:2604.05870v1, p. 51), normal form of a `G`-local circuit, with the layer
index of (i) corrected to `t ∈ [D]` and the number of colour classes `χ = max{χ'(G), 1}`: for a
`G`-local circuit `C` of depth `D` there are a partition `E = E_1 ∪ ⋯ ∪ E_χ` given by a proper edge
colouring and a `G`-local circuit
`C̃ = ((C̃_{D,χ} ∘ ⋯ ∘ C̃_{D,1}) ∘ C̃^pm_D) ∘ ⋯ ∘ ((C̃_{1,χ} ∘ ⋯ ∘ C̃_{1,1}) ∘ C̃^pm_1)` of depth
`(χ + 1) D` with the same action as `C` such that (i) each `C̃^pm_t` consists of single-qubit
preparations, measurements and identities, (ii) each `C̃_{t,α}` is unitary and local on the subgraph of the
edges `E_α`, and (iii) `C̃` is obtained from `C` by a depth-1 inflation move, two substitution moves
of depth 2, a depth-`(χ−1)` inflation move and a substitution move (of depth `χ`), through
well-formed intermediate circuits. -/
theorem lemma_5_3_1 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (C : Circuit V)
    (hC : C.WellFormed) (hloc : C.IsGLocal G) :
    let χ := max (edgeChromaticNumber G) 1
    ∃ (c : G.edgeSet → Fin χ) (C' : Circuit V), IsEdgeColoring G c ∧ C'.WellFormed ∧
      C'.IsGLocal G ∧ C'.depth = (χ + 1) * C.depth ∧ C'.channel = C.channel ∧
      (∀ t < C.depth, ∀ g ∈ C'.layerAt ((χ + 1) * t), g.IsPrepMeasIdle) ∧
      (∀ t < C.depth, ∀ α : Fin χ, ∀ g ∈ C'.layerAt ((χ + 1) * t + 1 + α),
        g.IsUnitaryGate ∧ g.IsLocalGate (colourClass G c α) id) ∧
      ∃ C₁ C₂ C₃ C₄ : Circuit V, C₁.WellFormed ∧ C₂.WellFormed ∧ C₃.WellFormed ∧ C₄.WellFormed ∧
        IsInflationMove 1 C C₁ ∧ IsSubstitutionMove 2 C₁ C₂ ∧
        IsSubstitutionMove 2 C₂ C₃ ∧ IsInflationMove (χ - 1) C₃ C₄ ∧ IsSubstitutionMove χ C₄ C' := by sorry

end FTOneShotEnt
