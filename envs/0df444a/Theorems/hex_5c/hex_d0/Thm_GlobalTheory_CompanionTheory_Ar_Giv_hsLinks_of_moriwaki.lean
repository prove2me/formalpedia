-- Prove2me | Theorems.hex_5c.hex_d0.Thm_GlobalTheory_CompanionTheory_Ar_Giv_hsLinks_of_moriwaki
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.hsLinks_of_moriwaki
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T01:14:35.467622+00:00
-- url     : https://prove2.me/theorems/5cd04a2b-8657-5531-8410-1cc99f06ae6d
-- title:
--   Giv: hs Links of moriwaki
-- statement:
--   The Giv construction uses the hs Links of moriwaki property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HsLinksOfMoriwaki.lean#L15-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HsLinksOfMoriwaki.lean#L15-L25

import Mathlib
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_4a.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_MoriwakiSt
import Definitions.hex_4a.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_Imports
import Definitions.hex_24.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_OfMoriwakiHS
import Definitions.hex_97.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_ImportsBis
import Definitions.hex_44.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_BigLineBundleMoriwaki
import Definitions.hex_61.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PZhangLowerX
import Definitions.hex_b2.hex_a0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_RingKrullDimLocalizationInt
import Definitions.hex_81.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HsLinksOfMoriwaki
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open ReciprocityTheory.ChartRestriction.G.Geo

theorem GlobalTheory.CompanionTheory.Ar.Giv.hsLinks_of_moriwaki :
    ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.MoriwakiHSStatement → ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.MoriwakiBigStatement →
      ArithmeticIntersectionNonneg ∧ SuccessiveMinimaLowerBound ∧ SuccessiveMinimaUpperBound ∧ ArithmeticVolumeLowerBound ∧
        GroundTheory.Heights₂.Heights.LowerBoundFree.ZhangLowerX.Statement ∧ GroundTheory.Heights₂.Heights.DimX.Statement := by sorry
