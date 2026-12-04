-- Prove2me | Theorems.hex_ae.hex_7f.Thm_PositivityTheory_RgBcC_Cxf_differentiableAt_inv
-- name    : PositivityTheory.RgBcC.Cxf.differentiableAt_inv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T13:33:29.679002+00:00
-- url     : https://prove2.me/theorems/ae7f9a9b-cc4c-51bd-82a2-ffe77356a9a5
-- title:
--   Cxf: differentiable At inv
-- statement:
--   The Cxf construction uses the differentiable At inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/AdjugateDifferentiability/DifferentiableAdjugate.lean#L63-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/AdjugateDifferentiability/DifferentiableAdjugate.lean#L63-L65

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

theorem PositivityTheory.RgBcC.Cxf.differentiableAt_inv (A0 : Matrix ι ι ℂ) (h : A0.det ≠ 0) : DifferentiableAt ℝ (fun A : Matrix ι ι ℂ => A⁻¹) A0 := by sorry
