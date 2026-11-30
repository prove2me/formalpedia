-- Prove2me | Theorems.hex_4f.hex_2c.Thm_P2M_PositivityTheory_RgBcC_CxeAvg_clm_mul__fc18f5e57ffa
-- name    : P2M_PositivityTheory_RgBcC_CxeAvg_clm_mul__fc18f5e57ffa
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:47:38.337375+00:00
-- url     : https://prove2.me/theorems/4f2c76c2-64c0-5631-878d-f715d5f1aa05
-- title:
--   P2 M Positivity Theory Rg Bc C Cxe Avg clm mul  fc18f5e57ffa: P2 M Positivity Theory Rg Bc C Cxe Avg clm mul  fc18f5e57ffa
-- statement:
--   The P2 M Positivity Theory Rg Bc C Cxe Avg clm mul  fc18f5e57ffa construction uses the P2 M Positivity Theory Rg Bc C Cxe Avg clm mul  fc18f5e57ffa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/HaarGramPositivity/AdjointInv.lean#L39-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/HaarGramPositivity/AdjointInv.lean#L39-L40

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
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.CxeAvg
open PositivityTheory.RgTw (Mat)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}

theorem P2M_PositivityTheory_RgBcC_CxeAvg_clm_mul__fc18f5e57ffa (lam : Fin n → ℤ) (A B : Matrix (Ix n lam) (Ix n lam) ℂ) :
    clm lam (A * B) = clm lam A * clm lam B := by sorry

alias «PositivityTheory».«RgBcC».«CxeAvg».«clm_mul'» := P2M_PositivityTheory_RgBcC_CxeAvg_clm_mul__fc18f5e57ffa
