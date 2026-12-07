-- Prove2me | Theorems.hex_92.hex_7a.Thm_QFTLocalOps_lemma_63
-- name    : QFTLocalOps.lemma_63
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:38:51.111156+00:00
-- url     : https://prove2.me/theorems/927a9728-5c57-56ab-a563-89c4e5955298
-- title:
--   Lemma 63 — Bell setups from the geometry (144)
-- statement:
--   Under (144) (spacelike box zones $S^X,T^X$; unbounded connected regions $J^X,K^X$ with $J^+(S^X)\supset J^X$, $J^-(T^X)\supset K^X$, $J^A\perp J^B$, $K^A\perp K^B$, $J^A\perp K^B$, $J^B\perp K^A$), for every compact $O\supset\bigcup_XS^X\cup T^X$ there are regions $R^X_+\subset J^X\cap O^+$, $U^X\subset K^X\cap O^-$, $R^X_-\subset O^-$ forming a Bell setup around $O$, with $R^A_+\perp U^B$, $R^B_+\perp U^A$ (J1).
--
--   Differences from the source:
--   - encoding: a time-oriented, oriented, smooth, paracompact, nonempty manifold with finitely many components, metric of signature (+,−,…,−), globally hyperbolic (no closed timelike curves, compact causal hulls of compacts) → `Spacetime E M`: Hausdorff manifold modelled on a finite-dimensional real inner product space `E`, the published `WallGSL.LorentzianMetric` (signature (−,+,…,+), time orientation by a continuous timelike vector field, causal relations by piecewise C¹ causal curves) plus these conditions; reason: the published Lorentzian-metric definition uses the opposite sign convention; g ↦ −g identifies the two classes of spacetimes
--   - reading: for any O ⊃ ⋃ S^X ∪ T^X → for any compact such O; reason: O is an interaction zone; for O = M no region lies in O⁺
--   - encoding: unbounded regions with a single connected component → regions whose closure is not compact and which are connected; reason: definitions on p. 4
-- source:
--   J. Mandrysch, R. Simmons, M. Navascués, Causality and realizability of local operations in quantum field theory, arXiv:2607.12976v2, p. 60, Lemma 63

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

/-- arXiv:2607.12976v2, Lemma 63, p. 60. Under the hypotheses (144) of Proposition 32 (spacelike
box zones `S^X, T^X`; unbounded connected regions `J^X, K^X` with `J⁺(S^X) ⊃ J^X`,
`J⁻(T^X) ⊃ K^X`, `J^A ⊥ J^B`, `K^A ⊥ K^B`, `J^A ⊥ K^B`, `J^B ⊥ K^A`), for every compact
`O ⊃ ⋃_X S^X ∪ T^X` there are regions `R^X_+ ⊂ J^X ∩ O⁺`, `U^X ⊂ K^X ∩ O⁻`, `R^X_- ⊂ O⁻` forming a
Bell setup around `O` (eq. (104)), and in addition `R^A_+ ⊥ U^B`, `R^B_+ ⊥ U^A` (J1). -/
theorem lemma_63 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [MeasurableSpace M] [BorelSpace M] (st : Spacetime E M) (Z : Spacetime.BoxZones M)
    (hZ : st.IsSpacelikeBoxZones Z) (JA JB KA KB : Set M)
    (hJA : st.IsRegion JA ∧ ¬ IsCompact (closure JA) ∧ IsConnected JA)
    (hJB : st.IsRegion JB ∧ ¬ IsCompact (closure JB) ∧ IsConnected JB)
    (hKA : st.IsRegion KA ∧ ¬ IsCompact (closure KA) ∧ IsConnected KA)
    (hKB : st.IsRegion KB ∧ ¬ IsCompact (closure KB) ∧ IsConnected KB)
    (h144 : JA ⊆ st.Jp Z.SA ∧ JB ⊆ st.Jp Z.SB ∧ KA ⊆ st.Jm Z.TA ∧ KB ⊆ st.Jm Z.TB ∧
      st.Disj JA JB ∧ st.Disj KA KB ∧ st.Disj JA KB ∧ st.Disj JB KA)
    (O : Set M) (hO : IsCompact O) (hZO : Z.union ⊆ O) :
    ∃ B : Spacetime.BellRegions M, st.IsBellSetup O B ∧
      B.RAp ⊆ JA ∩ st.outR O ∧ B.RBp ⊆ JB ∩ st.outR O ∧
      B.UA ⊆ KA ∩ st.inR O ∧ B.UB ⊆ KB ∩ st.inR O ∧
      B.RAm ⊆ st.inR O ∧ B.RBm ⊆ st.inR O ∧
      st.Disj B.RAp B.UB ∧ st.Disj B.RBp B.UA := by sorry

end QFTLocalOps
