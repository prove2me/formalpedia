-- Prove2me | Theorems.hex_7c.hex_c0.Thm_GlobalTheory_CompanionTheory_GelC_gelComm
-- name    : GlobalTheory.CompanionTheory.GelC.gelComm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:04:52.868099+00:00
-- url     : https://prove2.me/theorems/7cc0cfa8-1411-5f37-a302-f569c21c65cf
-- title:
--   Gel C: gel Comm
-- statement:
--   The Gel C construction uses the gel Comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GelfandOperatorsCommute.lean#L545-L577
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GelfandOperatorsCommute.lean#L545-L577

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_15.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableAtOfSmooth
import Definitions.hex_0d.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandOperatorsCommute
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ContDiff ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GelC
open PositivityTheory.RgTw (Mat)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.RCalc
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.GelC.gelComm : PositivityTheory.RgBcC.GelComm := by sorry
