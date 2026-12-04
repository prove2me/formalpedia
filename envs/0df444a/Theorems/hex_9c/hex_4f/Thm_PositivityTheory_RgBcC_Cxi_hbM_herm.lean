-- Prove2me | Theorems.hex_9c.hex_4f.Thm_PositivityTheory_RgBcC_Cxi_hbM_herm
-- name    : PositivityTheory.RgBcC.Cxi.hbM_herm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:02:42.267427+00:00
-- url     : https://prove2.me/theorems/9c4f1699-3237-5c9c-9de9-ffcee85053ce
-- title:
--   Cxi: hb M herm
-- statement:
--   The Cxi construction uses the hb M herm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/MultiDiagonalTraces/MtEqToMatrix.lean#L15-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/MultiDiagonalTraces/MtEqToMatrix.lean#L15-L15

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

theorem PositivityTheory.RgBcC.Cxi.hbM_herm (m : Md n) : (hbM m).IsHermitian := by sorry
