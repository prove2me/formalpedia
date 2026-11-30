-- Prove2me | Theorems.hex_ba.hex_6f.Thm_UpperTheory_isArchSmooth_of_contDiff_chart
-- name    : UpperTheory.isArchSmooth_of_contDiff_chart
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T22:13:18.668031+00:00
-- url     : https://prove2.me/theorems/ba6f3dfd-1a7b-52ba-b593-b0718f280f5d
-- title:
--   Upper Theory: is Arch Smooth of cont Diff chart
-- statement:
--   The Upper Theory construction uses the is Arch Smooth of cont Diff chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/IsArchSmoothOfContDiffChart.lean#L5-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/IsArchSmoothOfContDiffChart.lean#L5-L30

import Definitions.hex_d8.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_SiegelHeight
import Definitions.hex_eb.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_IsArchSmoothOfContDiffChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CuspRep GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm UpperTheory.V UpperTheory.V.Fb
open scoped ContDiff

theorem UpperTheory.isArchSmooth_of_contDiff_chart :
    UpperTheory.V.Fb.SmTo := by sorry
