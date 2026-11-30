-- Prove2me | Theorems.hex_85.hex_f5.Thm_P2M_PositivityTheory_RgBcC____f_fbd910fc0469
-- name    : P2M_PositivityTheory_RgBcC____f_fbd910fc0469
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:38:20.77775+00:00
-- url     : https://prove2.me/theorems/85f55038-2ccc-51a3-9f29-08663fc2293a
-- title:
--   P2 M Positivity Theory Rg Bc C    f fbd910fc0469: P2 M Positivity Theory Rg Bc C    f fbd910fc0469
-- statement:
--   The P2 M Positivity Theory Rg Bc C    f fbd910fc0469 construction uses the P2 M Positivity Theory Rg Bc C    f fbd910fc0469 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/SymZeroCommFrameMatrix.lean#L44-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/SymZeroCommFrameMatrix.lean#L44-L48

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

theorem P2M_PositivityTheory_RgBcC____f_fbd910fc0469 (H : Mat n) : lefΓ n lam * lefε n lam H = -(lefε n lam H * lefΓ n lam) := by sorry

alias «PositivityTheory».«RgBcC».«Γε_f» := P2M_PositivityTheory_RgBcC____f_fbd910fc0469
