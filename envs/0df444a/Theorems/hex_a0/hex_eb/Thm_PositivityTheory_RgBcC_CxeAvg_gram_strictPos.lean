-- Prove2me | Theorems.hex_a0.hex_eb.Thm_PositivityTheory_RgBcC_CxeAvg_gram_strictPos
-- name    : PositivityTheory.RgBcC.CxeAvg.gram_strictPos
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:19:22.632159+00:00
-- url     : https://prove2.me/theorems/a0ebec06-1b0f-5e9e-bc1f-11528c8f8162
-- title:
--   Cxe Avg: gram strict Pos
-- statement:
--   The Cxe Avg construction uses the gram strict Pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/HaarGramPositivity/GramStrictPos.lean#L58-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/HaarGramPositivity/GramStrictPos.lean#L58-L59

import Definitions.hex_d2.hex_ba.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_HaarGramPositivity_HasCompactSupportUK
import Definitions.hex_c2.hex_39.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_HaarGramPositivity_GramStrictPos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ComplexConjugate
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.CxeAvg
open PositivityTheory.RgTw (Mat)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}

theorem PositivityTheory.RgBcC.CxeAvg.gram_strictPos (hF : MatrixFrechetDerivativeAtZeroLaws) (lam : Fin n → ℤ) : IsStrictlyPositive (gramQ (n := n) lam) := by sorry
