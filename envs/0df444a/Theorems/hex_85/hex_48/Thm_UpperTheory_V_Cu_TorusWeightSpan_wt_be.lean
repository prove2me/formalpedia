-- Prove2me | Theorems.hex_85.hex_48.Thm_UpperTheory_V_Cu_TorusWeightSpan_wt_be
-- name    : UpperTheory.V.Cu.TorusWeightSpan.wt_be
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:43:54.657911+00:00
-- url     : https://prove2.me/theorems/85487d10-c682-5fc6-99bd-1f4475bf65f5
-- title:
--   Torus Weight Span: wt be
-- statement:
--   The Torus Weight Span construction uses the wt be property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalTwists/PTorusY.lean#L71-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalTwists/PTorusY.lean#L71-L71

import Definitions.hex_5a.hex_56.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_PromodularityCaseThree
import Definitions.hex_76.hex_08.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_PTorusY
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
open UpperTheory UpperTheory.V UpperTheory.V.Cu UpperTheory.V.Cu.TorusWeightSpan

theorem UpperTheory.V.Cu.TorusWeightSpan.wt_be : ∀ i j : Fin 4, wt i j = wBe → i = 1 ∧ j = 2 := by sorry
