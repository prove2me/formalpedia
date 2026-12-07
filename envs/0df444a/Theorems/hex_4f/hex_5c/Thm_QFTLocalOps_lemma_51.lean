-- Prove2me | Theorems.hex_4f.hex_5c.Thm_QFTLocalOps_lemma_51
-- name    : QFTLocalOps.lemma_51
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:35:40.185452+00:00
-- url     : https://prove2.me/theorems/4f5c15d8-5d94-53ca-b569-f753cdc6b9bd
-- title:
--   Lemma 51 — a chain of regions adapted to $O_1\prec\dots\prec O_n$
-- statement:
--   Let $O_1\prec\dots\prec O_n$ be compacts in a globally hyperbolic spacetime, $O=\bigcup_jO_j$, and $R_\pm\subset O^\pm$ regions with $R_+\subset D^+(R_-)$. Then there are regions $R^j_\pm$ with $R^j_+\subset D^+(R^j_-)$, $R^j_\pm\subset O_j^\pm$, $R^j_-=R^{j-1}_+$, $R^n_+=R_+$, $R^1_-=R_-$.
--
--   Differences from the source:
--   - encoding: a time-oriented, oriented, smooth, paracompact, nonempty manifold with finitely many components, metric of signature (+,−,…,−), globally hyperbolic (no closed timelike curves, compact causal hulls of compacts) → `Spacetime E M`: Hausdorff manifold modelled on a finite-dimensional real inner product space `E`, the published `WallGSL.LorentzianMetric` (signature (−,+,…,+), time orientation by a continuous timelike vector field, causal relations by piecewise C¹ causal curves) plus these conditions; reason: the published Lorentzian-metric definition uses the opposite sign convention; g ↦ −g identifies the two classes of spacetimes
--   - reading: O_1 ≺ … ≺ O_n (vector of compacts in causal order) → O_j ≺ O_k for all j < k; reason: the proof of Lemma 51 applies the two-set case to O_1 ≺ O_2 ∪ … ∪ O_n, which needs pairwise order
--   - encoding: n compacts O_1, …, O_n → n + 1 compacts indexed by Fin (n + 1); reason: the lemma presupposes at least one compact
-- source:
--   J. Mandrysch, R. Simmons, M. Navascués, Causality and realizability of local operations in quantum field theory, arXiv:2607.12976v2, p. 49, Lemma 51

import Mathlib
import Definitions.hex_aa.hex_ae.Def_WallGSL_Spacetime
import Definitions.hex_59.hex_d1.Def_QFTLocalOps_Spacetime

open scoped Manifold Topology ContDiff
open Set Filter

namespace QFTLocalOps

/-- arXiv:2607.12976v2, Lemma 51, p. 49. Let `O_1 ≺ … ≺ O_n` (here `n + 1` compacts indexed by
`Fin (n+1)`, with `O_j ≺ O_k` for all `j < k`) be compact causally orderable subsets of a
globally hyperbolic spacetime and `O = ⋃_j O_j`. Given regions `R_± ⊂ O^±` with
`R₊ ⊂ D⁺(R₋)`, there are regions `R^j_±` with (1) `R^j_+ ⊂ D⁺(R^j_-)`, (2) `R^j_± ⊂ O_j^±`,
(3) `R^j_- = R^{j-1}_+`, `R^n_+ = R₊`, `R^1_- = R₋`. -/
theorem lemma_51 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] (st : Spacetime E M) (n : ℕ) (O : Fin (n + 1) → Set M)
    (hO : ∀ j, IsCompact (O j)) (hord : ∀ j k, j < k → st.Prec (O j) (O k))
    (Rp Rm : Set M) (hRp : st.IsRegion Rp) (hRm : st.IsRegion Rm)
    (hRpO : Rp ⊆ st.outR (⋃ j, O j)) (hRmO : Rm ⊆ st.inR (⋃ j, O j)) (hD : Rp ⊆ st.Dp Rm) :
    ∃ Rjp Rjm : Fin (n + 1) → Set M,
      (∀ j, st.IsRegion (Rjp j) ∧ st.IsRegion (Rjm j)) ∧
      (∀ j, Rjp j ⊆ st.Dp (Rjm j)) ∧
      (∀ j, Rjp j ⊆ st.outR (O j) ∧ Rjm j ⊆ st.inR (O j)) ∧
      (∀ j : Fin n, Rjm j.succ = Rjp j.castSucc) ∧
      Rjp (Fin.last n) = Rp ∧ Rjm 0 = Rm := by sorry

end QFTLocalOps
