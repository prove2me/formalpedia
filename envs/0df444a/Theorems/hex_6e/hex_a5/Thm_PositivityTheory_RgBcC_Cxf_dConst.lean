-- Prove2me | Theorems.hex_6e.hex_a5.Thm_PositivityTheory_RgBcC_Cxf_dConst
-- name    : PositivityTheory.RgBcC.Cxf.dConst
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T13:33:21.298136+00:00
-- url     : https://prove2.me/theorems/6ea568cc-2bac-5202-aac4-c01f9e5b1402
-- title:
--   Cxf: d Const
-- statement:
--   The Cxf construction uses the d Const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/AdjugateDifferentiability/DifferentiableAdjugate.lean#L39-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/AdjugateDifferentiability/DifferentiableAdjugate.lean#L39-L39

import Definitions.hex_ce.hex_57.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_EigLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
namespace PositivityTheory.RgBcC.Cxf
end PositivityTheory.RgBcC.Cxf
set_option autoImplicit false
noncomputable section
open Matrix
open scoped Kronecker
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.Cxf
open PositivityTheory.RgTw (Mat)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option linter.unusedSectionVars false
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] [DecidableEq ι]

theorem PositivityTheory.RgBcC.Cxf.dConst (A : Matrix κ μ ℂ) : DifferentiableAt ℝ (fun _ : E => A) x := by sorry
