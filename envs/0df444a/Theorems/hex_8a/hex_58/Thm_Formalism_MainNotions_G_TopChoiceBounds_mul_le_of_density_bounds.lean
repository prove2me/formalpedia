-- Prove2me | Theorems.hex_8a.hex_58.Thm_Formalism_MainNotions_G_TopChoiceBounds_mul_le_of_density_bounds
-- name    : Formalism.MainNotions.G.TopChoiceBounds.mul_le_of_density_bounds
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:53:33.729129+00:00
-- url     : https://prove2.me/theorems/8a583d87-15c4-56e9-81ea-d1a7d90f00bf
-- title:
--   Top Choice Bounds: mul le of density bounds
-- statement:
--   The Top Choice Bounds construction uses the mul le of density bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TopChoiceBounds.lean#L3290-L3300
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TopChoiceBounds.lean#L3290-L3300

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_ae.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_CornerGLContinuity
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.TopChoiceBounds
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions
variable {D : D7} {L : SizeData₂ D}

theorem Formalism.MainNotions.G.TopChoiceBounds.mul_le_of_density_bounds {Np Cl N c0 a X' p p0 : ℝ} (hCl : 0 < Cl) (hN : 0 ≤ N) (ha : 0 < a) (hX : 0 < X') (hp : 0 < p)
    (hpp : p < p0) (h1 : Np ≤ 40 * Cl * N) (h2 : c0 ≤ 3 * (a / X')) (hc0 : 0 ≤ c0)
    (h3 : 120 * Cl * p0 ≤ X') : Np * c0 ≤ N * (a / p) := by sorry
