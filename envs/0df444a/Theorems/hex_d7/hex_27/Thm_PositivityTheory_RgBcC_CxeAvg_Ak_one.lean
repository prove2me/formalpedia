-- Prove2me | Theorems.hex_d7.hex_27.Thm_PositivityTheory_RgBcC_CxeAvg_Ak_one
-- name    : PositivityTheory.RgBcC.CxeAvg.Ak_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:19:11.433335+00:00
-- url     : https://prove2.me/theorems/d727a61a-e01e-53e6-a521-00e79b16f4ee
-- title:
--   Cxe Avg: Ak one
-- statement:
--   The Cxe Avg construction uses the Ak one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/HaarGramPositivity/HasCompactSupportUK.lean#L30-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/HaarGramPositivity/HasCompactSupportUK.lean#L30-L33

import Definitions.hex_47.hex_c3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_HaarGramPositivity_IntegralMulRightHaar
import Definitions.hex_d2.hex_ba.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_HaarGramPositivity_HasCompactSupportUK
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

theorem PositivityTheory.RgBcC.CxeAvg.Ak_one (hF : MatrixFrechetDerivativeAtZeroLaws) (lam : Fin n → ℤ) : Ak lam (1 : UK n) = 1 := by sorry
