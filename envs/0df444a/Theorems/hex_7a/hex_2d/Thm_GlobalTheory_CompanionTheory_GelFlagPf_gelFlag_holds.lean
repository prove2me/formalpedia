-- Prove2me | Theorems.hex_7a.hex_2d.Thm_GlobalTheory_CompanionTheory_GelFlagPf_gelFlag_holds
-- name    : GlobalTheory.CompanionTheory.GelFlagPf.gelFlag_holds
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:59:53.416042+00:00
-- url     : https://prove2.me/theorems/7a2df547-eea5-5843-a7ba-ecd38d899870
-- title:
--   Gel Flag Pf: gel Flag holds
-- statement:
--   The Gel Flag Pf construction uses the gel Flag holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContDiffMulRight.lean#L302-L302
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContDiffMulRight.lean#L302-L302

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_30.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandOperatorsCommuteStatement
import Definitions.hex_8b.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandOperatorNormalStatement
import Definitions.hex_8e.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContDiffMulRight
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
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GelFlagPf
open PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.GelFlagPf.gelFlag_holds : GelFlag := by sorry
