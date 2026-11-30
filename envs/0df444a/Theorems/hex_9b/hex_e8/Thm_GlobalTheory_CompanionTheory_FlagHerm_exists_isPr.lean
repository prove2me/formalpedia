-- Prove2me | Theorems.hex_9b.hex_e8.Thm_GlobalTheory_CompanionTheory_FlagHerm_exists_isPr
-- name    : GlobalTheory.CompanionTheory.FlagHerm.exists_isPr
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:55:35.00467+00:00
-- url     : https://prove2.me/theorems/9be85b64-39e1-5922-9575-77feea1a0139
-- title:
--   Flag Herm: exists is Pr
-- statement:
--   The Flag Herm construction uses the exists is Pr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FlagFieldHolds.lean#L33-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FlagFieldHolds.lean#L33-L51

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

theorem GlobalTheory.CompanionTheory.FlagHerm.exists_isPr (W : Submodule ℂ (Fin n → ℂ)) : ∃ Q : Mat n, IsPr Q (W : Set (Fin n → ℂ)) := by sorry
