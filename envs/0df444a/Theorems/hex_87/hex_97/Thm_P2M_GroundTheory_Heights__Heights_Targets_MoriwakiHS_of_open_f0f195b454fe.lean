-- Prove2me | Theorems.hex_87.hex_97.Thm_P2M_GroundTheory_Heights__Heights_Targets_MoriwakiHS_of_open_f0f195b454fe
-- name    : P2M_GroundTheory_Heights__Heights_Targets_MoriwakiHS_of_open_f0f195b454fe
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T00:46:47.170996+00:00
-- url     : https://prove2.me/theorems/8797e75d-e875-5c34-b048-b1f68a1eeabe
-- title:
--   P2 M Ground Theory Heights  Heights Targets Moriwaki HS of open f0f195b454fe: P2 M Ground Theory Heights  Heights Targets Moriwaki HS of open f0f195b454fe
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Moriwaki HS of open f0f195b454fe construction uses the P2 M Ground Theory Heights  Heights Targets Moriwaki HS of open f0f195b454fe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/MoriwakiHSClosed.lean#L16-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/MoriwakiHSClosed.lean#L16-L21

import Mathlib
import Definitions.hex_62.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_MoriwakiHSFull
import Definitions.hex_08.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRelSectionsLarge
import Definitions.hex_94.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRelChartPoly
import Definitions.hex_76.hex_45.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRelOneStep
import Definitions.hex_d9.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRelTorsionBound
import Definitions.hex_91.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_MoriwakiHSClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry GroundTheory.Heights₂.Heights.HilbertSamuel

theorem P2M_GroundTheory_Heights__Heights_Targets_MoriwakiHS_of_open_f0f195b454fe (hC : KH.CondStatement) (hG : GridSeparation.Statement)
    (hL2 : SectionL2Lattice.Statement) (hP : TensorPowerL2Degree.Statement)
    (hM : NefCountAlongMultiples.Statement) (hS : NefSmallSectionEventually.Statement)
    (hApx : NefSmallApprox.Statement) (hCurve : NefCountUpperCurve.Statement) :
    ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.MoriwakiHSStatement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«MoriwakiHS».«of_open» := P2M_GroundTheory_Heights__Heights_Targets_MoriwakiHS_of_open_f0f195b454fe
