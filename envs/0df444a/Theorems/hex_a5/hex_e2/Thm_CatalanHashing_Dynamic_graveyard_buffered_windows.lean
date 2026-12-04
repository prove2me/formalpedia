-- Prove2me | Theorems.hex_a5.hex_e2.Thm_CatalanHashing_Dynamic_graveyard_buffered_windows
-- name    : CatalanHashing.Dynamic.graveyard_buffered_windows
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-03T10:49:33.548676+00:00
-- url     : https://prove2.me/theorems/a5e2031b-59ad-598d-a41c-dc6bca4e2eaf
-- title:
--   Buffered graveyard dictionary when the slack exceeds the rebuild constant
-- statement:
--   Fix $\delta>0$. Choose uniform constants for the scan bound, word size, metadata and global state, and a positive integer $L$. In the regime $\varepsilon N>L$, construct a bounded dictionary that is correct almost surely on each valid oblivious trace and whose individual scan lengths are measurable. Put $T=\lceil\varepsilon N/L\rceil$ and use the parent lemma's window indices. For the ordinary operations $I_e$ in window $e$, assume their total charged update volume is less than $T$. Prove
--
--   $$\mathbb E\!\left[\sum_{i\in I_e}\mathrm{scan}_i\right]\le A\sum_{i\in I_e}b_i.$$
--
--   The dictionary is chosen before the trace and the window. It must also answer queries correctly in the states produced by boundary updates. The counter charges an insertion its item length, a deletion its key length, and a query zero. Thus the volume hypothesis bounds both insertion volume and the lengths of deleted static keys. The paper implements this regime by interleaving a static table, a low-load insertion structure, and a deletion table. Its within-window cost can be amortized over ordinary operations.
--
--   The constant metadata width is written as $b+2$ so the parent can also use two tag bits for a packed representation in the small-slack case. The parent proves the stated volume hypothesis from the deterministic window schedule.
-- source:
--   Conway, Komlós and Kuszmaul, Catalan Hashing: Efficient Linear Probing for Variable-Length Items, arXiv:2611.05235v1, §§8.1–8.2, the three-table construction, Lemmas 8.1–8.3, and the update procedures. The conservative single-counter schedule is the one in the parent implementation lemma. https://arxiv.org/html/2611.05235v1#S8

import Definitions.hex_dd.hex_20.Def_CatalanHashing_Dynamic_RebuildWindows

open MeasureTheory
open scoped NNReal ENNReal

namespace CatalanHashing.Dynamic

/-- The buffered construction for nontrivial slack with an explicit bound on
the update volume of each ordinary window. -/
theorem graveyard_buffered_windows :
    ∀ δ : ℝ, 0 < δ → ∃ A : ℝ≥0, ∃ L cw b cg : ℕ, 0 < L ∧
      ∀ N : ℕ, 1 ≤ N → ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → (L : ℝ) < ε * N →
      ∀ w : ℕ, (cw : ℝ) * Real.logb 2 N ≤ w →
        ∃ D : Dictionary N w (b+2), D.GlobalBounded (globalAllowance N cg) ∧
          ∀ σ : List (Op w), Valid N ε σ →
            (∀ i : Fin σ.length, Measurable (fun ω => (D.scanAt σ ω i : ℝ≥0∞))) ∧
            (∀ᵐ ω ∂(omegaMeasure w), D.Correct σ ω) ∧
            ∀ e : ℕ, let I := windowIndices ⌈ε * N / L⌉₊ σ e
              (∑ i ∈ I, σ[i].rebuildWords) < ⌈ε * N / L⌉₊ →
              (∫⁻ ω, ∑ i ∈ I, (D.scanAt σ ω i : ℝ≥0∞) ∂(omegaMeasure w)) ≤
                (A : ℝ≥0∞) * ∑ i ∈ I, ENNReal.ofReal (budget ε δ (liveBefore σ i) σ[i]) := by sorry

end CatalanHashing.Dynamic
