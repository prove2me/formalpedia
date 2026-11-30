-- Prove2me | Theorems.hex_a7.hex_cd.Thm_GlobalTheory_CompanionTheory_FlagHerm_IsPr_perp
-- name    : GlobalTheory.CompanionTheory.FlagHerm.IsPr.perp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:55:20.743627+00:00
-- url     : https://prove2.me/theorems/a7cddc04-a888-5fd4-9124-ce6d5ef586ed
-- title:
--   Is Pr: perp
-- statement:
--   The Is Pr construction uses the perp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FlagFieldHolds.lean#L67-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FlagFieldHolds.lean#L67-L85

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_78.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthFunctionFactsHold
import Definitions.hex_d0.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlagFieldHolds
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
open scoped ContDiff ComplexConjugate ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FlagHerm
open PositivityTheory.RgTw (Mat)
open PositivityTheory.RgBcC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.FlagHerm.IsPr.perp {Q : Mat n} {W : Submodule ℂ (Fin n → ℂ)} (h : IsPr Q (W : Set (Fin n → ℂ))) :
    IsPr (1 - Q) (perp W) := by sorry
