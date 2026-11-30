-- Prove2me | Theorems.hex_af.hex_7b.Thm_P2M_PositivityTheory_RgBcC_gam_mul__e461c2cc89bf
-- name    : P2M_PositivityTheory_RgBcC_gam_mul__e461c2cc89bf
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:35:30.990415+00:00
-- url     : https://prove2.me/theorems/af7bf908-81ad-54d7-8269-655e017dd1a8
-- title:
--   P2 M Positivity Theory Rg Bc C gam mul  e461c2cc89bf: P2 M Positivity Theory Rg Bc C gam mul  e461c2cc89bf
-- statement:
--   The P2 M Positivity Theory Rg Bc C gam mul  e461c2cc89bf construction uses the P2 M Positivity Theory Rg Bc C gam mul  e461c2cc89bf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/SymZeroCommFrameMatrix.lean#L37-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/SymZeroCommFrameMatrix.lean#L37-L37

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

theorem P2M_PositivityTheory_RgBcC_gam_mul__e461c2cc89bf (g h : Matrix (Md n) (Md n) ℂ) : gamM g * gamM h = gamM (g * h) := by sorry

alias «PositivityTheory».«RgBcC».«gam_mul'» := P2M_PositivityTheory_RgBcC_gam_mul__e461c2cc89bf
