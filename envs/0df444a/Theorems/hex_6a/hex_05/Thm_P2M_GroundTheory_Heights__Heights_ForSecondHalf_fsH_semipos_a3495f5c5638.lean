-- Prove2me | Theorems.hex_6a.hex_05.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_fsH_semipos_a3495f5c5638
-- name    : P2M_GroundTheory_Heights__Heights_ForSecondHalf_fsH_semipos_a3495f5c5638
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T01:13:07.177218+00:00
-- url     : https://prove2.me/theorems/6a0529c4-2a4a-5609-a28d-ff83635a7ddc
-- title:
--   P2 M Ground Theory Heights  Heights For Second Half fs H semipos a3495f5c5638: P2 M Ground Theory Heights  Heights For Second Half fs H semipos a3495f5c5638
-- statement:
--   The P2 M Ground Theory Heights  Heights For Second Half fs H semipos a3495f5c5638 construction uses the P2 M Ground Theory Heights  Heights For Second Half fs H semipos a3495f5c5638 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/SemipositiveHeights/PFSSmallCountBound.lean#L23-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/SemipositiveHeights/PFSSmallCountBound.lean#L23-L28

import Mathlib
import Definitions.hex_15.hex_8f.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_StFSSmallCountBound
import Definitions.hex_e7.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_FSScaled
import Definitions.hex_63.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PScaledFSTopPos
import Definitions.hex_3d.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPerturbSemipos
import Definitions.hex_a6.hex_de.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ZcombIsConjInvariantH
import Definitions.hex_94.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SmallSectionCountLeOfInjOn
import Definitions.hex_7f.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNefOnGenericOfSemipos
import Definitions.hex_a6.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PSmallGenHeightsNonneg
import Definitions.hex_3e.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PThmIUnique
import Definitions.hex_4a.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_MoriwakiSt
import Definitions.hex_52.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_PFSSmallCountBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ForSecondHalf
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I2 GroundTheory.Heights₂.Heights.HilbertSamuel MvPolynomial
  Filter Topology
noncomputable section
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_ForSecondHalf_fsH_semipos_a3495f5c5638 (P : Ideal (MRing ι)) : IsSemipositiveRel ⊥ P (fsH ι) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ForSecondHalf».«fsH_semipos» := P2M_GroundTheory_Heights__Heights_ForSecondHalf_fsH_semipos_a3495f5c5638
