-- Prove2me | Theorems.hex_4a.hex_7b.Thm_QFTLocalOps_corollary_54
-- name    : QFTLocalOps.corollary_54
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:38:01.229043+00:00
-- url     : https://prove2.me/theorems/4a7b87c3-df31-5c2c-b1af-cc2edf782d67
-- title:
--   Corollary 54 — Klein-Gordon fields are (null) generic
-- statement:
--   The massive Klein-Gordon fields in $1+1$- and $1+3$-dimensional Minkowski spacetime are generic. Klein-Gordon fields in $d\ge2$ dimensions on arbitrary (globally hyperbolic) spacetimes are null-generic.
--
--   Differences from the source:
--   - encoding: a time-oriented, oriented, smooth, paracompact, nonempty manifold with finitely many components, metric of signature (+,−,…,−), globally hyperbolic (no closed timelike curves, compact causal hulls of compacts) → `Spacetime E M`: Hausdorff manifold modelled on a finite-dimensional real inner product space `E`, the published `WallGSL.LorentzianMetric` (signature (−,+,…,+), time orientation by a continuous timelike vector field, causal relations by piecewise C¹ causal curves) plus these conditions; reason: the published Lorentzian-metric definition uses the opposite sign convention; g ↦ −g identifies the two classes of spacetimes
--   - encoding: Minkowski spacetime in 1+1 (1+3) dimensions → `st.IsMinkowski` (a diffeomorphism to E pulling back the flat form η_u) with `finrank ℝ E = 2` (resp. 4); reason: this is the class of spacetimes isometric to Minkowski space
--   - encoding: Klein-Gordon operator K = □_g + m² → `Φ.IsKleinGordon m`: K in every chart equals −|g|^{−1/2}∂_μ(|g|^{1/2}g^{μν}∂_ν) + m² for the (−,+,…,+) metric; reason: same operator, written for the negative metric
-- source:
--   J. Mandrysch, R. Simmons, M. Navascués, Causality and realizability of local operations in quantum field theory, arXiv:2607.12976v2, p. 51, Corollary 54

import Mathlib
import Definitions.hex_aa.hex_ae.Def_WallGSL_Spacetime
import Definitions.hex_c5.hex_e8.Def_QFTLocalOps_Weyl
import Definitions.hex_59.hex_d1.Def_QFTLocalOps_Spacetime
import Definitions.hex_92.hex_c1.Def_QFTLocalOps_FreeField
import Definitions.hex_0e.hex_5f.Def_QFTLocalOps_Generic

open scoped Manifold Topology ContDiff
open Set Filter MeasureTheory

namespace QFTLocalOps

/-- arXiv:2607.12976v2, Corollary 54, p. 51. The massive Klein-Gordon fields in `1+1`- and
`1+3`-dimensional Minkowski spacetimes are generic QFTs. Klein-Gordon fields in `d ≥ 2` spacetime
dimensions on arbitrary (globally hyperbolic) spacetimes are null-generic. -/
theorem corollary_54 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [MeasurableSpace M] [BorelSpace M] :
    (∀ st : Spacetime E M, st.IsMinkowski →
      (Module.finrank ℝ E = 2 ∨ Module.finrank ℝ E = 4) →
      ∀ m : ℝ, 0 < m → ∀ Φ : FreeScalarQFT st, Φ.IsKleinGordon m → Φ.IsGeneric) ∧
    (2 ≤ Module.finrank ℝ E → ∀ st : Spacetime E M, ∀ m : ℝ, ∀ Φ : FreeScalarQFT st,
      Φ.IsKleinGordon m → Φ.IsNullGeneric) := by sorry

end QFTLocalOps
