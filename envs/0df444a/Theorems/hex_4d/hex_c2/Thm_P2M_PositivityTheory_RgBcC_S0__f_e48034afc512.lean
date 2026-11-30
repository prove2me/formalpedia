-- Prove2me | Theorems.hex_4d.hex_c2.Thm_P2M_PositivityTheory_RgBcC_S0__f_e48034afc512
-- name    : P2M_PositivityTheory_RgBcC_S0__f_e48034afc512
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:44:03.081561+00:00
-- url     : https://prove2.me/theorems/4dc247f7-8c85-4fef-ad17-8c4b4b64b764
-- title:
--   P2 M Positivity Theory Rg Bc C S0  f e48034afc512: P2 M Positivity Theory Rg Bc C S0  f e48034afc512
-- statement:
--   The P2 M Positivity Theory Rg Bc C S0  f e48034afc512 construction uses the P2 M Positivity Theory Rg Bc C S0  f e48034afc512 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/SymZeroCommFrameMatrix.lean#L81-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/SymZeroCommFrameMatrix.lean#L81-L82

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

theorem P2M_PositivityTheory_RgBcC_S0__f_e48034afc512 : lefΓ n lam * lefS n lam 0 = lefS n lam 0 := by sorry

alias «PositivityTheory».«RgBcC».«S0Γ_f» := P2M_PositivityTheory_RgBcC_S0__f_e48034afc512
