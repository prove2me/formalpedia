-- Prove2me | Theorems.hex_97.hex_ce.Thm_QFTLocalOps_lemma_65
-- name    : QFTLocalOps.lemma_65
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:38:59.766084+00:00
-- url     : https://prove2.me/theorems/97ce12bd-ae1e-5028-88dd-3bf78a028e6f
-- title:
--   Lemma 65 (corrected: (K4), typo) — index sets of the Appendix K protocol
-- statement:
--   Let $O_1\prec\dots\prec O_n$ be compacts, $R^X_\pm,U^X$ a spacelike Bell setup around $\bigcup_jO_j$, $R^{X,j}_\pm$ regions as in (K3), and $A_j,B_j$ the index sets (K4)-(K5) with $A_n=B_n=\emptyset$. If $j\in A_j$ then $J^-(R^{A,j}_+)\supset O_j$, $j\notin B_j$ and $O_j\perp R^{B,j}_+$; the same holds with $A\leftrightarrow B$, $A_j\leftrightarrow B_j$.
--
--   Differences from the source:
--   - encoding: a time-oriented, oriented, smooth, paracompact, nonempty manifold with finitely many components, metric of signature (+,−,…,−), globally hyperbolic (no closed timelike curves, compact causal hulls of compacts) → `Spacetime E M`: Hausdorff manifold modelled on a finite-dimensional real inner product space `E`, the published `WallGSL.LorentzianMetric` (signature (−,+,…,+), time orientation by a continuous timelike vector field, causal relations by piecewise C¹ causal curves) plus these conditions; reason: the published Lorentzian-metric definition uses the opposite sign convention; g ↦ −g identifies the two classes of spacetimes
--   - reading: O_1 ≺ … ≺ O_n (vector of compacts in causal order) → O_j ≺ O_k for all j < k; reason: the proof of Lemma 51 applies the two-set case to O_1 ≺ O_2 ∪ … ∪ O_n, which needs pairwise order
--   - correction: (K4) X_m = {∅} → X_n = ∅; reason: typo: the recursion starts at the last node with no accessible outcomes
--   - correction: the replacements A ↔ B, A ↔ B → A ↔ B, A_j ↔ B_j; reason: typo: the second swap is of the index sets
--   - reading: the regions R^{X,j}_± of (K3) obtained from Lemma 51 → any regions satisfying (K3); reason: the lemma uses only (K3)
-- source:
--   J. Mandrysch, R. Simmons, M. Navascués, Causality and realizability of local operations in quantum field theory, arXiv:2607.12976v2, p. 62, Lemma 65

import Mathlib
import Definitions.hex_aa.hex_ae.Def_WallGSL_Spacetime
import Definitions.hex_c5.hex_e8.Def_QFTLocalOps_Weyl
import Definitions.hex_59.hex_d1.Def_QFTLocalOps_Spacetime
import Definitions.hex_92.hex_c1.Def_QFTLocalOps_FreeField
import Definitions.hex_c8.hex_8f.Def_QFTLocalOps_Bell
import Definitions.hex_0e.hex_5f.Def_QFTLocalOps_Generic
import Definitions.hex_d2.hex_43.Def_QFTLocalOps_Box

open scoped Manifold Topology ContDiff
open Set Filter MeasureTheory

namespace QFTLocalOps

/-- arXiv:2607.12976v2, Lemma 65, p. 62 (Appendix K). Let `O_1 ≺ … ≺ O_n` be compacts (nodes
`1, …, n`), `R^X_±, U^X` a spacelike Bell setup around `⋃_j O_j`, and `R^{X,j}_±` regions as in
(K3): `R^{X,j}_± ⊂ O_j^±`, `R^{X,j}_+ ⊂ D⁺(R^{X,j}_-)`, `R^{X,j}_- = R^{X,j-1}_+`, `R^{X,n}_+ = R^X_+`,
`R^{X,1}_- = R^X_-`. Let `A_j, B_j` be the index sets (K4)-(K5) (with `A_n = B_n = ∅`, the printed
"`X_m = {∅}`" read as `X_n = ∅`). If `j ∈ A_j`, then `J⁻(R^{A,j}_+) ⊃ O_j`, `j ∉ B_j` and
`O_j ⊥ R^{B,j}_+`; the same holds with `A ↔ B`, `A_j ↔ B_j`. -/
theorem lemma_65 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [MeasurableSpace M] [BorelSpace M] (st : Spacetime E M) (n : ℕ) (O : ℕ → Set M)
    (hO : ∀ j, 1 ≤ j → j ≤ n → IsCompact (O j))
    (hord : ∀ j k, 1 ≤ j → j < k → k ≤ n → st.Prec (O j) (O k))
    (B : Spacetime.BellRegions M)
    (hB : st.IsSpacelikeBellSetup (⋃ j ∈ Finset.Icc 1 n, O j) B)
    (RAp RAm RBp RBm : ℕ → Set M)
    (hreg : ∀ j, 1 ≤ j → j ≤ n → st.IsRegion (RAp j) ∧ st.IsRegion (RAm j) ∧
      st.IsRegion (RBp j) ∧ st.IsRegion (RBm j))
    (hK3 : ∀ j, 1 ≤ j → j ≤ n →
      RAp j ⊆ st.outR (O j) ∧ RAm j ⊆ st.inR (O j) ∧ RBp j ⊆ st.outR (O j) ∧
      RBm j ⊆ st.inR (O j) ∧ RAp j ⊆ st.Dp (RAm j) ∧ RBp j ⊆ st.Dp (RBm j))
    (hchain : ∀ j, 2 ≤ j → j ≤ n → RAm j = RAp (j - 1) ∧ RBm j = RBp (j - 1))
    (hends : RAp n = B.RAp ∧ RBp n = B.RBp ∧ RAm 1 = B.RAm ∧ RBm 1 = B.RBm) :
    ∀ j, 1 ≤ j → j ≤ n →
      (j ∈ st.idxSet O RAp n j →
        O j ⊆ st.Jm (RAp j) ∧ j ∉ st.idxSet O RBp n j ∧ st.Disj (O j) (RBp j)) ∧
      (j ∈ st.idxSet O RBp n j →
        O j ⊆ st.Jm (RBp j) ∧ j ∉ st.idxSet O RAp n j ∧ st.Disj (O j) (RAp j)) := by sorry

end QFTLocalOps
