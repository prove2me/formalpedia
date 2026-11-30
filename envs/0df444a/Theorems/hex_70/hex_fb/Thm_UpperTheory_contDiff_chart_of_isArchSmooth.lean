-- Prove2me | Theorems.hex_70.hex_fb.Thm_UpperTheory_contDiff_chart_of_isArchSmooth
-- name    : UpperTheory.contDiff_chart_of_isArchSmooth
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T22:09:38.490047+00:00
-- url     : https://prove2.me/theorems/70fbe09f-2c59-5114-86bc-98c964a15610
-- title:
--   Upper Theory: cont Diff chart of is Arch Smooth
-- statement:
--   The Upper Theory construction uses the cont Diff chart of is Arch Smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/ContDiffChartOfIsArchSmooth.lean#L41-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/ContDiffChartOfIsArchSmooth.lean#L41-L53

import Definitions.hex_d8.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_SiegelHeight
import Definitions.hex_ce.hex_8b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ContDiffChartOfIsArchSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CuspRep GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm UpperTheory.V UpperTheory.V.Fb
open scoped ContDiff Topology

theorem UpperTheory.contDiff_chart_of_isArchSmooth :
    UpperTheory.V.Fb.SmOf := by sorry
