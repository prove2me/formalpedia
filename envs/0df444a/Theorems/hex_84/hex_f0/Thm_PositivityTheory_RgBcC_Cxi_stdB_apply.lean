-- Prove2me | Theorems.hex_84.hex_f0.Thm_PositivityTheory_RgBcC_Cxi_stdB_apply
-- name    : PositivityTheory.RgBcC.Cxi.stdB_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:03:05.158359+00:00
-- url     : https://prove2.me/theorems/84f0cb54-f111-5ec3-b3b0-211cf754b069
-- title:
--   Cxi: std B apply
-- statement:
--   The Cxi construction uses the std B apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/MultiDiagonalTraces/MtEqToMatrix.lean#L89-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/MultiDiagonalTraces/MtEqToMatrix.lean#L89-L90

import Definitions.hex_c1.hex_66.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_MultiDiagonalTraces_TraceGamDiag
import Definitions.hex_ce.hex_2a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_MultiDiagonalTraces_MtEqToMatrix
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
open scoped ComplexConjugate
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.Cxi
open PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat hb)
variable {n : ℕ}

theorem PositivityTheory.RgBcC.Cxi.stdB_apply (m : Md n) : stdB n m = single (finProdFinEquiv.symm m).1 (finProdFinEquiv.symm m).2 1 := by sorry
