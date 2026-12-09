-- Prove2me | Theorems.hex_51.hex_c5.Thm_AdaptiveRefresh_Main_refresh_count_transcript_cover
-- name    : AdaptiveRefresh.Main.refresh_count_transcript_cover
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-09T20:24:41.325191+00:00
-- url     : https://prove2.me/theorems/51c5a095-8b02-58f1-8fbe-3181d3749ea0
-- title:
--   Lemma 4.2 — deterministic cover by fixed refresh transcripts
-- statement:
--   Let $m$ be the number of initial edges, $r=2t+3$, and $b=r-t-\lfloor r/8\rfloor$. There exists a family of at most $m^{2r}$ lists of tape-coordinate blocks, fixed independently of the tape. Every list has at least $b$ pairwise disjoint blocks, each containing at most $\Delta$ coordinates. If a run reaches $r$ refreshes, some list in the family passes every degree-violation test. For a block $A$, the test demands $|\sum_{j\in A}(\mathbf{1}\{\omega_j<p\}-p)|>\eta p\Delta/2$. The list represents the degree tests of a fixed refresh transcript. This is the deterministic covering step in the proof of Lemma 4.2.
-- source:
--   Adaptive Sparsifier Revisited, STOC 2027 submission #894, §4.2, printed pp. 8–9, Lemma 4.2 and Eq. (2). https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/894.pdf

import Mathlib
import Definitions.hex_d2.hex_d6.Def_AdaptiveRefresh_Main_RefreshProcess

open scoped BigOperators

namespace AdaptiveRefresh.Main

/-- Pointwise transcript cover for executions making too many refreshes. Each list
contains the sets of tape coordinates inspected by the degree repairs in one fixed
transcript. The family depends on the initial graph and parameters, not on the tape. -/
theorem refresh_count_transcript_cover (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (hctx : SamplingContext n G η) (S : Strategy) :
    let m := G.length
    let r := 2 * t + 3
    let b := r - t - r / 8
    let Δ := initialMaxDegree n G
    let p := samplingRate η Δ m
    ∃ candidates : Finset (List (Finset ℕ)),
      candidates.card ≤ m ^ (2 * r) ∧
      (∀ blocks ∈ candidates, b ≤ blocks.length ∧ blocks.Pairwise Disjoint ∧
        ∀ A ∈ blocks, (A.card : ℝ) ≤ Δ) ∧
      ∀ (ω : ℕ → ℝ), (∃ i, r ≤ (refreshRun n G η t false S ω i).refreshes) →
        ∃ blocks ∈ candidates, ∀ A ∈ blocks,
          η * p * Δ / 2 < |∑ j ∈ A, if ω j < p then 1 - p else 0 - p| := by sorry

end AdaptiveRefresh.Main
