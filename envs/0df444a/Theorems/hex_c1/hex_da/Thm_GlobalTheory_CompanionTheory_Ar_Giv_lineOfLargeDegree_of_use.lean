-- Prove2me | Theorems.hex_c1.hex_da.Thm_GlobalTheory_CompanionTheory_Ar_Giv_lineOfLargeDegree_of_use
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.lineOfLargeDegree_of_use
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:28:35.299512+00:00
-- url     : https://prove2.me/theorems/c1da9e33-31d3-5547-a483-57c69214d2d9
-- title:
--   Giv: line Of Large Degree of use
-- statement:
--   The Giv construction uses the line Of Large Degree of use property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/MoriwakiBigness/HilbertSamuelApplications/LineOfLargeDegreeOfUse.lean#L10-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/MoriwakiBigness/HilbertSamuelApplications/LineOfLargeDegreeOfUse.lean#L10-L88

import Mathlib
import Definitions.hex_8c.hex_a7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_MoriwakiBigness_HilbertSamuelApplications_HsLinksOfUse
import Definitions.hex_ff.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LineOfLargeDegreeOfMoriwaki
import Definitions.hex_2d.hex_70.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_MoriwakiBigness_HilbertSamuelApplications_LineOfLargeDegreeOfUse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open GroundTheory.Heights₂.Heights

theorem GlobalTheory.CompanionTheory.Ar.Giv.lineOfLargeDegree_of_use :
    ReciprocityTheory.ChartRestriction.G.Geo.ArithIntersectionSystemStatement → PositivityTheory.MbHsUse.HSUse →
      ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.MoriwakiBigStatement → ReciprocityTheory.ChartRestriction.G.Geo.ResK.ResKStatement →
        GroundTheory.Heights₂.Heights.LineOfLargeDegree.Statement := by sorry
