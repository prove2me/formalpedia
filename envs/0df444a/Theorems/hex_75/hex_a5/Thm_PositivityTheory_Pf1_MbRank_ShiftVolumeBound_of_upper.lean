-- Prove2me | Theorems.hex_75.hex_a5.Thm_PositivityTheory_Pf1_MbRank_ShiftVolumeBound_of_upper
-- name    : PositivityTheory.Pf1.MbRank.ShiftVolumeBound.of_upper
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:11:17.292176+00:00
-- url     : https://prove2.me/theorems/75a50d47-ba00-51cf-acd6-11cd39588454
-- title:
--   Shift Volume Bound: of upper
-- statement:
--   The Shift Volume Bound construction uses the of upper property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/MoriwakiBigness/MoriwakiRankBounds/OfUpper.lean#L11-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/MoriwakiBigness/MoriwakiRankBounds/OfUpper.lean#L11-L70

import Mathlib
import Definitions.hex_a2.hex_e2.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_MoriwakiBigness_MoriwakiRankBounds_Development
import Definitions.hex_d5.hex_b6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_MoriwakiBigness_MoriwakiRankBounds_OfUpper
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.MbRank
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter Topology
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section

theorem PositivityTheory.Pf1.MbRank.ShiftVolumeBound.of_upper (hSep : ShiftSectionSeparation.Statement)
    (hCount : SeparatedSmallCount.Statement) (hRank : ShiftSectionsRankUpper.Statement) :
    ShiftVolumeBound.Statement := by sorry
