-- Prove2me | Theorems.hex_da.hex_38.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ChartKernel_blockDeg_le_totalDegree_d0d9a8369410
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ChartKernel_blockDeg_le_totalDegree_d0d9a8369410
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:34:56.43874+00:00
-- url     : https://prove2.me/theorems/da380f4f-077f-4d26-9c51-7b9fcc5fdab5
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Chart Kernel block Deg le total Degree d0d9a8369410: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Chart
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Chart Kernel block Deg le total Degree d0d9a8369410 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Chart Kernel block Deg le total Degree d0d9a8369410 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/BlockDegLeTotalDegree.lean#L26-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/BlockDegLeTotalDegree.lean#L26-L33

import Mathlib
import Definitions.hex_97.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTerFurther
import Definitions.hex_5a.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_BlockDegLeTotalDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mConeMapOver mIdealOver)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.ChartKernel
variable {S : Type} [CommRing S] {K : Type} [Fintype K] {ι : K → Type}
omit [Fintype K]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ChartKernel_blockDeg_le_totalDegree_d0d9a8369410 (g : MvPolynomial (Σ k, ι k) S) :
    ∀ e ∈ g.support, ∀ k, blockDeg e k ≤ g.totalDegree := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«ChartKernel».«blockDeg_le_totalDegree» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ChartKernel_blockDeg_le_totalDegree_d0d9a8369410
