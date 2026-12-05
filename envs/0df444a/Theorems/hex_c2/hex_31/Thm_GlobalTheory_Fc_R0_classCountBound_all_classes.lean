-- Prove2me | Theorems.hex_c2.hex_31.Thm_GlobalTheory_Fc_R0_classCountBound_all_classes
-- name    : GlobalTheory.Fc.R0.classCountBound_all_classes
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:17:51.682494+00:00
-- url     : https://prove2.me/theorems/c23136cf-ab3e-5bbf-b269-056feff19a8b
-- title:
--   R0: class Count Bound all classes
-- statement:
--   The R0 construction uses the class Count Bound all classes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ClassCountBoundParamsLambdaConstructedPoints.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ClassCountBoundParamsLambdaConstructedPoints.lean#L14-L15

import Mathlib
import Definitions.hex_75.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ClassCountBoundAtConstructedPoints
import Definitions.hex_b3.hex_54.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ScaleOneLeA
import Definitions.hex_48.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ClassNumberClosed
import Definitions.hex_5e.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ClassCountBoundParamsLambdaConstructedPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Fc GlobalTheory.Fc.R0
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.Mem.Top GlobalTheory.Fc

theorem GlobalTheory.Fc.R0.classCountBound_all_classes (𝒜 : FamClass) : ClassCountBoundAllPoints 𝒜 := by sorry
