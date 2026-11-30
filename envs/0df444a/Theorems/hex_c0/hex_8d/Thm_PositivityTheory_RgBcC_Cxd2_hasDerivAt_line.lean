-- Prove2me | Theorems.hex_c0.hex_8d.Thm_PositivityTheory_RgBcC_Cxd2_hasDerivAt_line
-- name    : PositivityTheory.RgBcC.Cxd2.hasDerivAt_line
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:50:46.095477+00:00
-- url     : https://prove2.me/theorems/c08d3088-f626-5992-a95a-3e4cc9fc6a5b
-- title:
--   Cxd2: has Deriv At line
-- statement:
--   The Cxd2 construction uses the has Deriv At line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/InverseLineDerivatives/HasDerivAtRmOne.lean#L23-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/InverseLineDerivatives/HasDerivAtRmOne.lean#L23-L34

import Definitions.hex_a5.hex_7b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_InverseLineDerivatives_AtTraceT
import Definitions.hex_3a.hex_7d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_InverseLineDerivatives_HasDerivAtRmOne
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
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.Cxd2
open PositivityTheory.RgTw (Mat)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}

theorem PositivityTheory.RgBcC.Cxd2.hasDerivAt_line {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : Mat n → W} {x : Mat n}
    (hf : DifferentiableAt ℝ f x) (X : Mat n) :
    HasDerivAt (fun t : ℝ => f (x * (1 + t • X))) (fderiv ℝ f x (x * X)) 0 := by sorry
