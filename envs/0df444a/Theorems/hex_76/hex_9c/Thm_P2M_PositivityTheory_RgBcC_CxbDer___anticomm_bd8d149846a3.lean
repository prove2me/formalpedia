-- Prove2me | Theorems.hex_76.hex_9c.Thm_P2M_PositivityTheory_RgBcC_CxbDer___anticomm_bd8d149846a3
-- name    : P2M_PositivityTheory_RgBcC_CxbDer___anticomm_bd8d149846a3
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:38:33.577998+00:00
-- url     : https://prove2.me/theorems/769c79fa-624c-5935-a115-5c256888d34d
-- title:
--   P2 M Positivity Theory Rg Bc C Cxb Der   anticomm bd8d149846a3: P2 M Positivity Theory Rg Bc C Cxb Der   anticomm bd8d149846a3
-- statement:
--   The P2 M Positivity Theory Rg Bc C Cxb Der   anticomm bd8d149846a3 construction uses the P2 M Positivity Theory Rg Bc C Cxb Der   anticomm bd8d149846a3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/ContractionDerivatives/SumSingleSmul.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/ContractionDerivatives/SumSingleSmul.lean#L23-L25

import Definitions.hex_50.hex_76.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_SwapLaws
import Definitions.hex_5f.hex_9e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_ContractionDerivatives_SumSingleSmul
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

theorem P2M_PositivityTheory_RgBcC_CxbDer___anticomm_bd8d149846a3 (a b : Md n → ℂ) :
    ExteriorAlgebra.ι ℂ a * ExteriorAlgebra.ι ℂ b = -(ExteriorAlgebra.ι ℂ b * ExteriorAlgebra.ι ℂ a) := by sorry

alias «PositivityTheory».«RgBcC».«CxbDer».«ι_anticomm» := P2M_PositivityTheory_RgBcC_CxbDer___anticomm_bd8d149846a3
