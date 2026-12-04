-- Prove2me | Theorems.hex_56.hex_a3.Thm_CatalanHashing_Dynamic_graveyard_window_implementation
-- name    : CatalanHashing.Dynamic.graveyard_window_implementation
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-03T10:34:57.94619+00:00
-- url     : https://prove2.me/theorems/56a38e5c-ee65-50f7-a929-c2b570800342
-- title:
--   Graveyard Catalan hashing within one update-volume window
-- statement:
--   For each $\delta>0$ there are uniform constants $A\ge0$ and positive $L$, and word, metadata, and global-space constants as in Theorem 1.4. For every admissible $N,\varepsilon,w$, construct one bounded dictionary that answers all queries of each valid oblivious sequence correctly almost surely and has measurable individual scan lengths. Set $T=\lceil\varepsilon N/L\rceil$ and mark each operation that crosses a multiple of $T$ charged words. For each window, the expected sum of scan lengths of its unmarked operations is at most $A$ times the sum of their individual Theorem 1.4 budgets. Correctness covers marked operations and the states they produce. The window estimate is amortized across its ordinary operations.
--
--   This is the implementation and within-window analysis of §§8.1–8.2, with a conservative deterministic schedule. Each crossing update can incorporate its change into a fresh static table. Between crossings, ordinary insertions and deleted keys together contribute fewer than $T$ words. Taking $L$ sufficiently large keeps both auxiliary tables within the original volume limits. A threshold of one allows every update to rebuild. The development still needs the physical decision-tree implementation, query correctness, measurability, and the estimates from the low-load structure, interleaving, and static searches. The parent reduction handles the cost of all boundary updates separately.
-- source:
--   Conway, Komlós and Kuszmaul, Catalan Hashing: Efficient Linear Probing for Variable-Length Items, arXiv:2611.05235v1, §§8.1–8.3 (the update budget, Lemmas 8.1–8.3, and the scan part of Proposition 8.4). https://arxiv.org/html/2611.05235v1#S8

import Definitions.hex_dd.hex_20.Def_CatalanHashing_Dynamic_RebuildWindows

open MeasureTheory
open scoped NNReal ENNReal

namespace CatalanHashing.Dynamic

/-- The graveyard dictionary with a conservative update counter. Only ordinary
operations enter the scan estimate for each window. -/
theorem graveyard_window_implementation :
    ∀ δ : ℝ, 0 < δ → ∃ A : ℝ≥0, ∃ L cw b cg : ℕ, 0 < L ∧
      ∀ N : ℕ, 1 ≤ N → ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∀ w : ℕ, (cw : ℝ) * Real.logb 2 N ≤ w →
        ∃ D : Dictionary N w b, D.GlobalBounded (globalAllowance N cg) ∧
          ∀ σ : List (Op w), Valid N ε σ →
            (∀ i : Fin σ.length, Measurable (fun ω => (D.scanAt σ ω i : ℝ≥0∞))) ∧
            (∀ᵐ ω ∂(omegaMeasure w), D.Correct σ ω) ∧
            ∀ e : ℕ, let I := windowIndices ⌈ε * N / L⌉₊ σ e
              (∫⁻ ω, ∑ i ∈ I, (D.scanAt σ ω i : ℝ≥0∞) ∂(omegaMeasure w)) ≤
                (A : ℝ≥0∞) * ∑ i ∈ I, ENNReal.ofReal (budget ε δ (liveBefore σ i) σ[i]) := by sorry

end CatalanHashing.Dynamic
