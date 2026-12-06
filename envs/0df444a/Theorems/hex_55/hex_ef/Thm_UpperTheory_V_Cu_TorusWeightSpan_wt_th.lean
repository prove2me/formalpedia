-- Prove2me | Theorems.hex_55.hex_ef.Thm_UpperTheory_V_Cu_TorusWeightSpan_wt_th
-- name    : UpperTheory.V.Cu.TorusWeightSpan.wt_th
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:43:41.33481+00:00
-- url     : https://prove2.me/theorems/55efb667-6ed8-5cc7-80f6-7b112f7ad95b
-- title:
--   Torus Weight Span: wt th
-- statement:
--   The Torus Weight Span construction uses the wt th property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalTwists/PTorusY.lean#L75-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalTwists/PTorusY.lean#L75-L75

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

theorem UpperTheory.V.Cu.TorusWeightSpan.wt_th : ∀ i j : Fin 4, wt i j = wTh → i = 0 ∧ j = 3 := by sorry
