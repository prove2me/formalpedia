-- Prove2me | Theorems.hex_6e.hex_4e.Thm_PositivityTheory_RgBcC_swap_rhoW_k
-- name    : PositivityTheory.RgBcC.swap_rhoW_k
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:37:48.339473+00:00
-- url     : https://prove2.me/theorems/6e4e8326-f646-5e00-bdb0-5f2cdbc2d021
-- title:
--   Rg Bc C: swap rho W k
-- statement:
--   The Rg Bc C construction uses the swap rho W k property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/SymZeroCommFrameMatrix.lean#L120-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/SymZeroCommFrameMatrix.lean#L120-L122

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
variable (hu : IsUnit (sqQ lam)) (hS : SwapLaws)
include hu hS

theorem PositivityTheory.RgBcC.swap_rhoW_k (k : Matrix.unitaryGroup (Fin n) ℂ) : swapJ lam * rhoW lam k.1 = rhoW lam k.1 * swapJ lam := by sorry
