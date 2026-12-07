-- Prove2me | Theorems.hex_59.hex_fc.Thm_ScroogeSRQC_Main_corollary_2
-- name    : ScroogeSRQC.Main.corollary_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:36:30.013506+00:00
-- url     : https://prove2.me/theorems/59fc3af3-07cf-5645-8b6c-b7f0306162be
-- title:
--   Corollary 2 (corrected: for grids of side $\ge N_0$) — independent generators of narrow column width or column-wise indecomposable and hole-free
-- statement:
--   **Corollary 2.** Let $a,b\ge1$ and let $d$ be a depth. **Good** circuits, column width $\mathrm{cw}$, holes ($\lceil a\log_2n\rceil\times1$ strips on which a Pauli is the identity) and column-wise decomposability are as in Appendix C 3. There is $N_0$ such that for every grid with $\sqrt n\ge N_0$ and every Good depth-$d$ 2D brickwork Clifford circuit, the Z-type stabilizer subgroup of the output state $|\psi\rangle$ admits a set $G$ of independent generators such that for every $P\in G$, either $\mathrm{cw}(P)\le b\log_2n+1$, or $P$ is not column-wise decomposable and has no hole.
--
--   Generators of the second kind have weight at least $a\log_2n$ in every column they touch; they carry all long-range conditional correlations of the output distribution.
--
--   Differences from the source:
--   - correction: every √n × √n grid → grids of side m ≥ N₀(a, b, d); reason: the proof (PDF p. 45) uses that A1 ∪ B1 and A2 ∪ B2 are lightcone separated ('since A1 and A2 are lightcone separated', 'By lightcone cancellation'), which needs dist(A1, A2) ≥ √n/3 to exceed 2b log₂ n plus the lightcone width of depth d, true only for n large; the appendix is asymptotic ('constant-depth', '1 − 1/poly(n)'); excluded cases: grids of side below N₀(a, b, d)
--   - reading: Good: all Scrooge-Hypothesis events and the Corollary 1 events for every tripartition in T occur (PDF p. 45) → the property the proof uses: for every (A1, A2) ∈ T, a Z-type Pauli on A1 stabilizing up to sign the post-measurement state for every outcome of positive probability on [n] \ (A1 ∪ A2) stabilizes up to sign ρ_{A1} for at least one such outcome; reason: the paper's definition mixes probabilities over circuits and outcomes; this is the consequence its proof invokes ('Since U is Good, …'); one outcome suffices for the proof and is implied by any reading in which the Corollary 1 event occurs for some outcome
--   - generalization: constant-depth 2D random Clifford circuits of depth d > d* → every depth d and every circuit with Clifford gates that is Good; reason: Good is the only property of the circuit the proof uses; random circuits above d* are instances
--   - encoding: strips of a log₂ n × 1 qubits, L = columns 1..√n/2 → strips of ⌈a log₂ n⌉ × 1 qubits, L = columns c with c ≤ √n/2, other thresholds compared as real numbers; reason: a strip has an integer height; the remaining comparisons are unchanged
--   - encoding: a set of independent generators → a list of Z-type stabilizers of |ψ⟩ none of whose nonempty sub-products is the identity, such that every Z-type stabilizer is a sub-product; reason: definition of an independent generating set
-- source:
--   Y. Liu, M. McGinley, T. Schuster, D. Gosset, Conditional dependence and Scrooge ensembles in shallow random quantum circuits, arXiv:2608.12255v1, Appendix C 3, PDF p. 46, Corollary 2

import Mathlib
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU
import Definitions.hex_17.hex_17.Def_ScroogeSRQC_Main_Basic
import Definitions.hex_fa.hex_c0.Def_ScroogeSRQC_Main_Stabilizer
import Definitions.hex_ae.hex_88.Def_ScroogeSRQC_Main_Circuit
import Definitions.hex_f6.hex_14.Def_ScroogeSRQC_Main_Algorithm1
import Definitions.hex_a0.hex_30.Def_ScroogeSRQC_Main_CliffordStructure

noncomputable section

namespace ScroogeSRQC.Main

open Matrix

/-- **Corollary 2** (arXiv:2608.12255v1, Appendix C 3, PDF p. 46; corrected: for grids of side at
least `N₀(a, b, d)`). For constants `a, b ≥ 1` and depth `d` there is `N₀` such that, for every
`m ≥ N₀` and every Good depth-`d` 2D brickwork circuit with Clifford gates on the `m × m` grid,
the Z-type stabilizer subgroup of the output state `|ψ⟩` admits a set `G` of independent
generators such that every `P ∈ G` either has `cw(P) ≤ b log₂ n + 1`, or is not column-wise
decomposable and has no hole. -/
theorem corollary_2 (a b : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) (d : ℕ) :
    ∃ N0 : ℕ, ∀ m : ℕ, N0 ≤ m → ∀ g : Gates m d,
      (∀ i, IsClifford (g i : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)) → Good a b g →
      ∃ G : List (Bool × (GQ m → Bool)), IsIndepZGenerators (outState g) G ∧
        ∀ p ∈ G, (colWidth p.2 : ℝ) ≤ b * log2n m + 1 ∨
          (¬ ColDecomposable b (outState g) p ∧ ¬ HasHole a p.2) := by sorry

end ScroogeSRQC.Main
