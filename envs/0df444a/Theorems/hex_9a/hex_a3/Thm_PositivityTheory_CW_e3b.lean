-- Prove2me | Theorems.hex_9a.hex_a3.Thm_PositivityTheory_CW_e3b
-- name    : PositivityTheory.CW.e3b
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:54:05.49274+00:00
-- url     : https://prove2.me/theorems/9aa31967-1605-557f-8ae9-34f39dd549f8
-- title:
--   CW: e3b
-- statement:
--   The CW construction uses the e3b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/HilbertSchmidtSqEq.lean#L40-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/HilbertSchmidtSqEq.lean#L40-L87

import Definitions.hex_8d.hex_31.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_SmoothSeminormAndSobolevBounds
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_e9.hex_78.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_HilbertSchmidtSqEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum
open ReciprocityTheory.ChartRestriction.DS (actM casimirK)
open PositivityTheory PositivityTheory.CW
open MatrixActionLinear

theorem PositivityTheory.CW.e3b : faceMap_castSucc_comp_eq_succ := by sorry
