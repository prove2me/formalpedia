-- Prove2me | Theorems.hex_91.hex_47.Thm_QFTLocalOps_lemma_61
-- name    : QFTLocalOps.lemma_61
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:38:17.46948+00:00
-- url     : https://prove2.me/theorems/9147750e-54d9-5195-ac77-ca66f4f34790
-- title:
--   Lemma 61 — singular along null directions implies two-site null-genericity
-- statement:
--   A scalar QFT whose commutator function is singular along null directions (G4) is two-site null-generic.
--
--   Differences from the source:
--   - encoding: a time-oriented, oriented, smooth, paracompact, nonempty manifold with finitely many components, metric of signature (+,−,…,−), globally hyperbolic (no closed timelike curves, compact causal hulls of compacts) → `Spacetime E M`: Hausdorff manifold modelled on a finite-dimensional real inner product space `E`, the published `WallGSL.LorentzianMetric` (signature (−,+,…,+), time orientation by a continuous timelike vector field, causal relations by piecewise C¹ causal curves) plus these conditions; reason: the published Lorentzian-metric definition uses the opposite sign convention; g ↦ −g identifies the two classes of spacetimes
--   - encoding: wave front set WF(E) and the null pairs (N⁺×N⁻)_r ∪ (N⁻×N⁺)_r → `Φ.WF` defined through cut-offs and conic neighbourhoods in the product of the preferred charts at x and y; `nullRelated` built from null geodesic segments with covectors λ g(γ',·) at both ends; reason: WF is chart independent; the tangent covector of a geodesic is parallel
-- source:
--   J. Mandrysch, R. Simmons, M. Navascués, Causality and realizability of local operations in quantum field theory, arXiv:2607.12976v2, p. 54, Lemma 61

import Mathlib
import Definitions.hex_aa.hex_ae.Def_WallGSL_Spacetime
import Definitions.hex_c5.hex_e8.Def_QFTLocalOps_Weyl
import Definitions.hex_59.hex_d1.Def_QFTLocalOps_Spacetime
import Definitions.hex_92.hex_c1.Def_QFTLocalOps_FreeField
import Definitions.hex_0e.hex_5f.Def_QFTLocalOps_Generic

open scoped Manifold Topology ContDiff
open Set Filter MeasureTheory

namespace QFTLocalOps

/-- arXiv:2607.12976v2, Lemma 61, p. 54. A scalar QFT whose commutator function `E` is singular
along null directions (G4) is two-site null-generic. -/
theorem lemma_61 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [MeasurableSpace M] [BorelSpace M] {st : Spacetime E M} (Φ : FreeScalarQFT st)
    (hsing : Φ.IsSingularAlongNull) : Φ.IsTwoSiteNullGeneric := by sorry

end QFTLocalOps
