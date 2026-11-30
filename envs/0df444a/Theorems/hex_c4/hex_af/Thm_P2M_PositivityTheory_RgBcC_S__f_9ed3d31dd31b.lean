-- Prove2me | Theorems.hex_c4.hex_af.Thm_P2M_PositivityTheory_RgBcC_S__f_9ed3d31dd31b
-- name    : P2M_PositivityTheory_RgBcC_S__f_9ed3d31dd31b
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:40:00.950681+00:00
-- url     : https://prove2.me/theorems/c4afc8c2-fa26-5b58-8013-eec37f3372d8
-- title:
--   P2 M Positivity Theory Rg Bc C S  f 9ed3d31dd31b: P2 M Positivity Theory Rg Bc C S  f 9ed3d31dd31b
-- statement:
--   The P2 M Positivity Theory Rg Bc C S  f 9ed3d31dd31b construction uses the P2 M Positivity Theory Rg Bc C S  f 9ed3d31dd31b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/SymZeroCommFrameMatrix.lean#L70-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/SymZeroCommFrameMatrix.lean#L70-L72

import Definitions.hex_0d.hex_27.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_InvCancelRight
import Definitions.hex_7f.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_SymZeroCommFrameMatrix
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
open scoped Kronecker ContDiff ComplexConjugate
open PositivityTheory PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat hb)
variable {n : ℕ} {lam : Fin n → ℤ}
variable (hu : IsUnit (sqQ lam)) (hG : GamMul) (hC : GamCre)
include hu hG
include hC

theorem P2M_PositivityTheory_RgBcC_S__f_9ed3d31dd31b (s : ℝ) (H : Mat n) : lefS n lam s * lefε n lam H = (s : ℂ) • (lefε n lam H * lefS n lam s) := by sorry

alias «PositivityTheory».«RgBcC».«Sε_f» := P2M_PositivityTheory_RgBcC_S__f_9ed3d31dd31b
