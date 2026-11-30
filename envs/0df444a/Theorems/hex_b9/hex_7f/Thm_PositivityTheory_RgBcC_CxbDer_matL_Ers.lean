-- Prove2me | Theorems.hex_b9.hex_7f.Thm_PositivityTheory_RgBcC_CxbDer_matL_Ers
-- name    : PositivityTheory.RgBcC.CxbDer.matL_Ers
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T13:55:47.308445+00:00
-- url     : https://prove2.me/theorems/b97ff787-fddd-5f4c-98fd-76dc2b5f7d4c
-- title:
--   Cxb Der: mat L Ers
-- statement:
--   The Cxb Der construction uses the mat L Ers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/ContractionDerivatives/DerTop.lean#L43-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/ContractionDerivatives/DerTop.lean#L43-L46

import Definitions.hex_5f.hex_9e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_ContractionDerivatives_SumSingleSmul
import Definitions.hex_5e.hex_71.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_ContractionDerivatives_DerTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ContDiff
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.CxbDer
open PositivityTheory.RgBcC
variable {n : ℕ}

theorem PositivityTheory.RgBcC.CxbDer.matL_Ers (r s : Md n) : matL n (Ers r s) = creL n (Pi.single r 1) * annL n (Pi.single s 1) := by sorry
