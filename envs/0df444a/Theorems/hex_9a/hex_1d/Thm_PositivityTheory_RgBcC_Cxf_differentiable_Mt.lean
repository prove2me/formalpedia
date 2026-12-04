-- Prove2me | Theorems.hex_9a.hex_1d.Thm_PositivityTheory_RgBcC_Cxf_differentiable_Mt
-- name    : PositivityTheory.RgBcC.Cxf.differentiable_Mt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T07:07:52.909673+00:00
-- url     : https://prove2.me/theorems/9a1d5e2b-21f0-5290-99c8-bde83b4d76cb
-- title:
--   Cxf: differentiable Mt
-- statement:
--   The Cxf construction uses the differentiable Mt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/AdjugateDifferentiability/DifferentiableMt.lean#L29-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/AdjugateDifferentiability/DifferentiableMt.lean#L29-L37

import Definitions.hex_ce.hex_57.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_EigLocal
import Definitions.hex_7b.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_AdjugateDifferentiability_EpowCongr
import Definitions.hex_c0.hex_bc.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_AdjugateDifferentiability_DifferentiableMt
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
open scoped Kronecker
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.Cxf
open PositivityTheory.RgTw (Mat)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {κ μ : Type} [Fintype κ] [Fintype μ]
variable {n : ℕ}

theorem PositivityTheory.RgBcC.Cxf.differentiable_Mt : Differentiable ℝ (Mt (n := n)) := by sorry
