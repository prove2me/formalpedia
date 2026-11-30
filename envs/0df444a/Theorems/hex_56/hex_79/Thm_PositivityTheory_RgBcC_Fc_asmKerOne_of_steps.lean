-- Prove2me | Theorems.hex_56.hex_79.Thm_PositivityTheory_RgBcC_Fc_asmKerOne_of_steps
-- name    : PositivityTheory.RgBcC.Fc.asmKerOne_of_steps
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:24:09.910486+00:00
-- url     : https://prove2.me/theorems/56790332-dc70-415c-978e-27e3c7bc50ba
-- title:
--   Fc: asm Ker One of steps
-- statement:
--   The Fc construction uses the asm Ker One of steps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/FriedrichsKernels/AsmKerOneOfSteps.lean#L7-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/FriedrichsKernels/AsmKerOneOfSteps.lean#L7-L13

import Definitions.hex_f0.hex_37.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_CalcSteps
import Definitions.hex_d2.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_AsmKerOneOfSteps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
open PositivityTheory.RgBcC

theorem PositivityTheory.RgBcC.Fc.asmKerOne_of_steps (hC : AsmCpt) (hS : CalcSteps) (hO : SmoothOp) (hP : PWdecay) (hK : KerCore)
    (hL : KerLoc) (hW : KerW) : AsmKerOne := by sorry
