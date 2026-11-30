-- Prove2me | Theorems.hex_60.hex_e5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockGraphDeg_x__ne_zero_d0d7496c522b
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockGraphDeg_x__ne_zero_d0d7496c522b
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:18:01.204967+00:00
-- url     : https://prove2.me/theorems/60e5e2db-6f22-5c14-88c0-9f72e813892b
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Graph Deg x  ne zero d0d7496c522b: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Graph Deg x  ne zero d0d7496c522b
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Graph Deg x  ne zero d0d7496c522b construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Graph Deg x  ne zero d0d7496c522b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockGraphDeg.lean#L30-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockGraphDeg.lean#L30-L39

import Mathlib
import Definitions.hex_69.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockGraphDeg
import Definitions.hex_52.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockGraphFibreRatio
import Definitions.hex_91.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsChartRankAdjoin
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_e3.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockGraphDeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockGraphDeg

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockGraphDeg_x__ne_zero_d0d7496c522b {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {K₂ : Type} [Fintype K₂]
    {ι₂ : K₂ → Type} [∀ k, Fintype (ι₂ k)] {P : Ideal (MRing ι)} {g : (Σ k, ι₂ k) → MRing ι}
    (G : GenFibre (inrV (ι := ι) (ι₂ := ι₂)) (graphIdeal P g)) (k : K) (i : ι k)
    (hi : (X ⟨k, i⟩ : MRing ι) ∉ P) : G.x' ⟨Sum.inl k, i⟩ ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockGraphDeg».«x'_ne_zero» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockGraphDeg_x__ne_zero_d0d7496c522b
