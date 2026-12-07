-- Prove2me | Theorems.hex_a9.hex_fc.Thm_QFTLocalOps_lemma_56
-- name    : QFTLocalOps.lemma_56
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:37:44.767556+00:00
-- url     : https://prove2.me/theorems/a9fc459e-e4f3-5b9b-817c-c7e65c76429c
-- title:
--   Lemma 56 — linearly independent tuples are dense
-- statement:
--   Let $\Phi$ be two-site generic (resp. two-site null-generic). For regular compacts $K_1,\dots,K_m$ and open $V$ with $V\cap J(K_j)\ne\emptyset$ (resp. $V\cap N(K_j)\ne\emptyset$) for all $j$, the set $T^V_K$ of tuples $f_j\in C_0^\infty(K_j)$ with $\xi_V(f_1),\dots,\xi_V(f_m)$ linearly independent (G7) is dense in $C_0^\infty(K_1)\times\dots\times C_0^\infty(K_m)$.
--
--   Differences from the source:
--   - encoding: a time-oriented, oriented, smooth, paracompact, nonempty manifold with finitely many components, metric of signature (+,−,…,−), globally hyperbolic (no closed timelike curves, compact causal hulls of compacts) → `Spacetime E M`: Hausdorff manifold modelled on a finite-dimensional real inner product space `E`, the published `WallGSL.LorentzianMetric` (signature (−,+,…,+), time orientation by a continuous timelike vector field, causal relations by piecewise C¹ causal curves) plus these conditions; reason: the published Lorentzian-metric definition uses the opposite sign convention; g ↦ −g identifies the two classes of spacetimes
--   - encoding: density in C₀^∞(K_1) × … × C₀^∞(K_m) → sequential density for `TestTendsto` (convergence of all chart derivatives uniformly on compacts with supports in a fixed compact); reason: the test-function topology on C₀^∞(K) is metrizable, so closure equals sequential closure
-- source:
--   J. Mandrysch, R. Simmons, M. Navascués, Causality and realizability of local operations in quantum field theory, arXiv:2607.12976v2, p. 51, Lemma 56

import Mathlib
import Definitions.hex_aa.hex_ae.Def_WallGSL_Spacetime
import Definitions.hex_c5.hex_e8.Def_QFTLocalOps_Weyl
import Definitions.hex_59.hex_d1.Def_QFTLocalOps_Spacetime
import Definitions.hex_92.hex_c1.Def_QFTLocalOps_FreeField
import Definitions.hex_0e.hex_5f.Def_QFTLocalOps_Generic

open scoped Manifold Topology ContDiff
open Set Filter MeasureTheory

namespace QFTLocalOps

/-- arXiv:2607.12976v2, Lemma 56, p. 51. Let `Φ` be a two-site generic (resp. two-site
null-generic) QFT. Then for every vector of regular compacts `K = (K_j)_{j=1}^m` and every open
`V` with `V ∩ J(K_j) ≠ ∅` (resp. `V ∩ N(K_j) ≠ ∅`) for all `j`, the set `T^V_K` of `m`-tuples of
test functions `f_j ∈ C₀^∞(K_j)` with `ξ_V(f_1), …, ξ_V(f_m)` linearly independent (G7) is dense
in `C₀^∞(K_1) × … × C₀^∞(K_m)`. -/
theorem lemma_56 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [MeasurableSpace M] [BorelSpace M] {st : Spacetime E M} (Φ : FreeScalarQFT st) :
    (Φ.IsTwoSiteGeneric → ∀ (m : ℕ) (K : Fin m → Set M), (∀ j, IsRegularCompact (K j)) →
      ∀ V : Set M, IsOpen V → (∀ j, (V ∩ st.J (K j)).Nonempty) →
        IsDenseInTestProduct E K (Φ.TVK V K)) ∧
    (Φ.IsTwoSiteNullGeneric → ∀ (m : ℕ) (K : Fin m → Set M), (∀ j, IsRegularCompact (K j)) →
      ∀ V : Set M, IsOpen V → (∀ j, (V ∩ st.N (K j)).Nonempty) →
        IsDenseInTestProduct E K (Φ.TVK V K)) := by sorry

end QFTLocalOps
