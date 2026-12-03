-- Prove2me | Theorems.hex_d5.hex_25.Thm_P2M_PositivityTheory_RgBcC_frMulK__e7e4dd6ac1c6
-- name    : P2M_PositivityTheory_RgBcC_frMulK__e7e4dd6ac1c6
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:42:52.525155+00:00
-- url     : https://prove2.me/theorems/d5258404-cdf6-5a35-8ffa-bd6022ac0937
-- title:
--   P2 M Positivity Theory Rg Bc C fr Mul K  e7e4dd6ac1c6: P2 M Positivity Theory Rg Bc C fr Mul K  e7e4dd6ac1c6
-- statement:
--   The P2 M Positivity Theory Rg Bc C fr Mul K  e7e4dd6ac1c6 construction uses the P2 M Positivity Theory Rg Bc C fr Mul K  e7e4dd6ac1c6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/HaarGramPositivity/AdjointInv.lean#L56-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/HaarGramPositivity/AdjointInv.lean#L56-L63

import Definitions.hex_b9.hex_c6.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_FrMulK
import Definitions.hex_c2.hex_39.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_HaarGramPositivity_GramStrictPos
import Definitions.hex_30.hex_c2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_HaarGramPositivity_AdjointInv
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
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgBcC
open PositivityTheory.RgBcC.CxeAvg
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem P2M_PositivityTheory_RgBcC_frMulK__e7e4dd6ac1c6 (hF : MatrixFrechetDerivativeAtZeroLaws) (hA : Avg) : FrMulK := by sorry

alias «PositivityTheory».«RgBcC».«frMulK'» := P2M_PositivityTheory_RgBcC_frMulK__e7e4dd6ac1c6
