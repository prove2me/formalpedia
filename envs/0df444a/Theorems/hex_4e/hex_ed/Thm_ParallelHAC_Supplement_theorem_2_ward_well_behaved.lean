-- Prove2me | Theorems.hex_4e.hex_ed.Thm_ParallelHAC_Supplement_theorem_2_ward_well_behaved
-- name    : ParallelHAC.Supplement.theorem_2_ward_well_behaved
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-11-16T00:34:08.037304+00:00
-- url     : https://prove2.me/theorems/4eed0bb3-df90-4a1a-b9a4-ee1e460102f2
-- title:
--   Theorem 2 — Ward's linkage is well-behaved
-- statement:
--   There are constants $\kappa>0$, $a>0$, $c_\Delta\ge1$ and $b>0$ such that for every dimension $k$ and every finite point set $P\subseteq\mathbb R^k$ Ward's linkage $d_{\mathrm{Ward}}$ is well-behaved on $P$ (Definition 6):
--   1. it is nonnegative and symmetric on nonempty clusters of $P$;
--   2. it is $\alpha$-packable (Definition 1) with $\alpha=a(\log_2|P|+1)^a$ (which contains the $\alpha=O(\log n)$ of Lemma 9) and exponent $\kappa k$, for every family of nonempty clusters of $P$, disjoint or not;
--   3. it satisfies the approximate triangle inequality (Definition 2) with constant $c_\Delta$;
--   4. it is weight-stable (Definition 3) and average-reducible (Definition 4);
--   5. it has poly-bounded diameter (Definition 5) with polynomial $b|P|^b$.
--
--   Together with Theorem 3 this gives the dendrogram height bound $\tilde O(k^{O(k)})$ for every $c$-approximate Ward's HAC with poly($n$) aspect ratio, $c=O(1)$.
--
--   **Formalization Note** The conclusion is the base mission's `ParallelHAC.WellBehaved P k κ a cΔ b d_Ward` together with `PackableAll`, with the constants chosen before $k$ and $P$. Ward's linkage is the page's two-case definition (`wardLinkage`).
--
--   Differences from the source:
--   - encoding: 'well-behaved' with α = Õ(1), packing exponent O(k), a fixed constant c∆ and poly(|P|) (Definitions 1, 2, 5, 6) → ∃ κ a cΔ b with 0 < κ, 0 < a, 1 ≤ cΔ, 0 < b, chosen before k and P; α = a(log₂|P| + 1)^a, exponent κk, polynomial b|P|^b (the base mission's ParallelHAC.WellBehaved); reason: pins the asymptotic notation exactly as the published goal Theorem 3 reads it, so the conclusion is its hypothesis; cΔ ≥ 1 is allowed by p.19 ('Taking c∆ ≥ 1, as we may'): a constant that works can be raised to 1
--   - reading: Definitions 1–5 for all A, B, C ⊆ ℝ^k (packing: every family 𝒞 ⊆ 2^{ℝ^k}); α and poly(|P|) in terms of the instance size n → for every k and every finite P ⊆ EuclideanSpace ℝ (Fin k), the axioms for all nonempty clusters A, B, C ⊆ P and all finite families of nonempty clusters of P, with n = |P|; reason: α = Õ(1) and poly(|P|) only make sense relative to an instance; P is arbitrary, so the triangle, weight-stability and average-reducibility clauses for any finite nonempty A, B, C ⊆ ℝ^k follow with P = A ∪ B ∪ C; clusters are nonempty (the centroid of ∅ is undefined)
--   - encoding: Definition 1 packs every family of clusters → ParallelHAC.WellBehaved (whose packing clause is for pairwise disjoint families) together with PackableAll (every family, disjoint or not); reason: the published WellBehaved weakens packing to disjoint families as a hypothesis; the extra conjunct restores Definition 1 as printed, so the conclusion is the paper's
-- source:
--   Bateni, Dhulipala, Fletcher, Gowda, Hershkowitz, Jayaram, Łącki, Parallel Hierarchical Agglomerative Clustering in Low Dimensions, arXiv:2507.20047 (sha256 a21061c8…), §2.1, Theorem 2, p.6 (PDF p.9); restated p.16 (PDF p.19), proof Lemmas 9–13, pp.16–18 (PDF pp.19–21)

import Mathlib
import Definitions.hex_20.hex_9d.Def_ParallelHAC_WellBehaved
import Definitions.hex_f3.hex_ac.Def_ParallelHAC_Supplement_wardLinkage
import Definitions.hex_b4.hex_67.Def_ParallelHAC_Supplement_PackableAll

namespace ParallelHAC.Supplement

/-- **Theorem 2** (p.6): Ward's linkage `d_Ward` is well-behaved (Definition 6).

There are constants `κ > 0`, `a > 0`, `cΔ ≥ 1`, `b > 0` such that for every dimension `k` and
every finite point set `P ⊆ ℝ^k`, `d_Ward` is well-behaved on `P` in the sense of the base
mission's `ParallelHAC.WellBehaved` (packability with `α = a (log₂ |P| + 1)^a`, which contains
the `α = O(log n)` of Lemma 9, and exponent `κ k`; triangle constant `cΔ`; weight-stability;
average-reducibility; poly-bounded diameter with `b |P|^b`), and moreover packs every family of
clusters of `P`, disjoint or not (`PackableAll`, Definition 1 as printed).
Source: arXiv:2507.20047 (sha256 a21061c8…), §2.1, Theorem 2, printed p.6 (PDF p.9); restated
p.16 (PDF p.19), proof Lemmas 9–13, pp.16–18.

**Formalization Note.** The constants are chosen before `k` and `P`. Ward's linkage is the page's
two-case definition (`wardLinkage`). -/
theorem theorem_2_ward_well_behaved :
    ∃ κ a cΔ b : ℝ, 0 < κ ∧ 0 < a ∧ 1 ≤ cΔ ∧ 0 < b ∧
      ∀ (k : ℕ) (P : Finset (EuclideanSpace ℝ (Fin k))),
        ParallelHAC.WellBehaved P k κ a cΔ b (wardLinkage k) ∧
          PackableAll P k κ a (wardLinkage k) := by sorry

end ParallelHAC.Supplement
