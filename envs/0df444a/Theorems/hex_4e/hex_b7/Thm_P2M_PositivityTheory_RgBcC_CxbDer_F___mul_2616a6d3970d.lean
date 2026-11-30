-- Prove2me | Theorems.hex_4e.hex_b7.Thm_P2M_PositivityTheory_RgBcC_CxbDer_F___mul_2616a6d3970d
-- name    : P2M_PositivityTheory_RgBcC_CxbDer_F___mul_2616a6d3970d
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:38:32.668315+00:00
-- url     : https://prove2.me/theorems/4eb71656-2d6a-5191-b682-e0cdb859f165
-- title:
--   P2 M Positivity Theory Rg Bc C Cxb Der F   mul 2616a6d3970d: P2 M Positivity Theory Rg Bc C Cxb Der F   mul 2616a6d3970d
-- statement:
--   The P2 M Positivity Theory Rg Bc C Cxb Der F   mul 2616a6d3970d construction uses the P2 M Positivity Theory Rg Bc C Cxb Der F   mul 2616a6d3970d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/ContractionDerivatives/SumSingleSmul.lean#L106-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/ContractionDerivatives/SumSingleSmul.lean#L106-L110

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

theorem P2M_PositivityTheory_RgBcC_CxbDer_F___mul_2616a6d3970d (m : Md n → ℂ) (x : abelian₂ n) :
    F (ExteriorAlgebra.ι ℂ m * x) = fun g => Phi n (mvL m g) (F x g) := by sorry

alias «PositivityTheory».«RgBcC».«CxbDer».«F_ι_mul» := P2M_PositivityTheory_RgBcC_CxbDer_F___mul_2616a6d3970d
