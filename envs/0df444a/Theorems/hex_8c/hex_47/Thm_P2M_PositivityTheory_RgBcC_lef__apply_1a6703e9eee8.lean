-- Prove2me | Theorems.hex_8c.hex_47.Thm_P2M_PositivityTheory_RgBcC_lef__apply_1a6703e9eee8
-- name    : P2M_PositivityTheory_RgBcC_lef__apply_1a6703e9eee8
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:14:56.936129+00:00
-- url     : https://prove2.me/theorems/8c47cb11-c7d9-5969-a982-9a4dcf1b6516
-- title:
--   P2 M Positivity Theory Rg Bc C lef  apply 1a6703e9eee8: P2 M Positivity Theory Rg Bc C lef  apply 1a6703e9eee8
-- statement:
--   The P2 M Positivity Theory Rg Bc C lef  apply 1a6703e9eee8 construction uses the P2 M Positivity Theory Rg Bc C lef  apply 1a6703e9eee8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/FrameZeroApply.lean#L37-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/FrameZeroApply.lean#L37-L37

import Definitions.hex_ce.hex_57.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_EigLocal
import Definitions.hex_8c.hex_ee.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_FrameZeroApply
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

theorem P2M_PositivityTheory_RgBcC_lef__apply_1a6703e9eee8 (H : Mat n) : lefι n lam H = cjL lam (annL n (cf n H) ⊗ₖ (1 : Matrix (Jd n lam × Jd n lam) (Jd n lam × Jd n lam) ℂ)) := by sorry

alias «PositivityTheory».«RgBcC».«lefι_apply» := P2M_PositivityTheory_RgBcC_lef__apply_1a6703e9eee8
