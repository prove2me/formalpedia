-- Prove2me | Theorems.hex_d5.hex_59.Thm_P2M_PositivityTheory_RgBcC____f_87861a0e9047
-- name    : P2M_PositivityTheory_RgBcC____f_87861a0e9047
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:52:12.493009+00:00
-- url     : https://prove2.me/theorems/d5593f13-8f9b-42a2-b8d7-828590843d85
-- title:
--   P2 M Positivity Theory Rg Bc C    f 87861a0e9047: P2 M Positivity Theory Rg Bc C    f 87861a0e9047
-- statement:
--   The P2 M Positivity Theory Rg Bc C    f 87861a0e9047 construction uses the P2 M Positivity Theory Rg Bc C    f 87861a0e9047 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/SymZeroCommFrameMatrix.lean#L51-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/SymZeroCommFrameMatrix.lean#L51-L56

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

theorem P2M_PositivityTheory_RgBcC____f_87861a0e9047 (H : Mat n) : lefΓ n lam * lefι n lam H = -(lefι n lam H * lefΓ n lam) := by sorry

alias «PositivityTheory».«RgBcC».«Γι_f» := P2M_PositivityTheory_RgBcC____f_87861a0e9047
