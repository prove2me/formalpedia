-- Prove2me | Theorems.hex_9a.hex_0b.Thm_P2M_PositivityTheory_RgBcC__sq_f_7953796d7214
-- name    : P2M_PositivityTheory_RgBcC__sq_f_7953796d7214
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:38:23.481523+00:00
-- url     : https://prove2.me/theorems/9a0b90f9-7936-5b41-9da4-83a0ccf18759
-- title:
--   P2 M Positivity Theory Rg Bc C  sq f 7953796d7214: P2 M Positivity Theory Rg Bc C  sq f 7953796d7214
-- statement:
--   The P2 M Positivity Theory Rg Bc C  sq f 7953796d7214 construction uses the P2 M Positivity Theory Rg Bc C  sq f 7953796d7214 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/SymZeroCommFrameMatrix.lean#L39-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/SymZeroCommFrameMatrix.lean#L39-L41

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

theorem P2M_PositivityTheory_RgBcC__sq_f_7953796d7214 : lefΓ n lam * lefΓ n lam = 1 := by sorry

alias «PositivityTheory».«RgBcC».«Γsq_f» := P2M_PositivityTheory_RgBcC__sq_f_7953796d7214
