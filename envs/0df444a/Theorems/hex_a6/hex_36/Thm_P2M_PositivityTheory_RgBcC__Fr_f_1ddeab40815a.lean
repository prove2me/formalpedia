-- Prove2me | Theorems.hex_a6.hex_36.Thm_P2M_PositivityTheory_RgBcC__Fr_f_1ddeab40815a
-- name    : P2M_PositivityTheory_RgBcC__Fr_f_1ddeab40815a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:40:05.550725+00:00
-- url     : https://prove2.me/theorems/a636b89f-140e-55f8-bccd-e27023b3d6d8
-- title:
--   P2 M Positivity Theory Rg Bc C  Fr f 1ddeab40815a: P2 M Positivity Theory Rg Bc C  Fr f 1ddeab40815a
-- statement:
--   The P2 M Positivity Theory Rg Bc C  Fr f 1ddeab40815a construction uses the P2 M Positivity Theory Rg Bc C  Fr f 1ddeab40815a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/SymZeroCommFrameMatrix.lean#L58-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/SymZeroCommFrameMatrix.lean#L58-L60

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

theorem P2M_PositivityTheory_RgBcC__Fr_f_1ddeab40815a (x : Mat n) : lefΓ n lam * lefFr n lam x = lefFr n lam x * lefΓ n lam := by sorry

alias «PositivityTheory».«RgBcC».«ΓFr_f» := P2M_PositivityTheory_RgBcC__Fr_f_1ddeab40815a
