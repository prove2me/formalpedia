-- Prove2me | Theorems.hex_78.hex_0d.Thm_PositivityTheory_RgBcC_Cxf_dT
-- name    : PositivityTheory.RgBcC.Cxf.dT
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T13:33:28.997239+00:00
-- url     : https://prove2.me/theorems/780d249c-51a4-5088-acbe-f54d1eff8972
-- title:
--   Cxf: d T
-- statement:
--   The Cxf construction uses the d T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/AdjugateDifferentiability/DifferentiableAdjugate.lean#L37-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/AdjugateDifferentiability/DifferentiableAdjugate.lean#L37-L37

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

theorem PositivityTheory.RgBcC.Cxf.dT {F : E → Matrix κ μ ℂ} (hF : DifferentiableAt ℝ F x) : DifferentiableAt ℝ (fun y => (F y)ᵀ) x := by sorry
