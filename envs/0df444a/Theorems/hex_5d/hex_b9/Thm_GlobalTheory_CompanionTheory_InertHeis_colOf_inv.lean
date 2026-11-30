-- Prove2me | Theorems.hex_5d.hex_b9.Thm_GlobalTheory_CompanionTheory_InertHeis_colOf_inv
-- name    : GlobalTheory.CompanionTheory.InertHeis.colOf_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-24T18:49:39.476879+00:00
-- url     : https://prove2.me/theorems/5db95106-0f6c-44a2-a69c-ea40b94359ca
-- title:
--   Inert Heis: col Of inv
-- statement:
--   The Inert Heis construction uses the col Of inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/TwistedProofs/HeisenbergMatrixFacts.lean#L154-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/TwistedProofs/HeisenbergMatrixFacts.lean#L154-L159

import Mathlib
import Definitions.hex_b9.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasLenOfLatLen
import Definitions.hex_c1.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_HeisenbergMatrixFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.UG Matrix GlobalTheory.SatakeWeyl GlobalTheory.InertZeta
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.InertHeis
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {σ : L →+* L} {N : ℕ}

theorem GlobalTheory.CompanionTheory.InertHeis.colOf_inv {u : GU σ (N + 2)} (hu : u ∈ radQ σ N) : colOf u⁻¹ = -colOf u := by sorry
