-- Prove2me | Theorems.hex_79.hex_95.Thm_GlobalTheory_CompanionTheory_InertCoset_exists_unit_coord
-- name    : GlobalTheory.CompanionTheory.InertCoset.exists_unit_coord
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-24T17:02:01.017515+00:00
-- url     : https://prove2.me/theorems/79959dbd-6b7c-4a65-a5c7-087e9d01c925
-- title:
--   Inert Coset: exists unit coord
-- statement:
--   The Inert Coset construction uses the exists unit coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/TwistedProofs/CosetSurjectiveOfLevi.lean#L351-L383
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/TwistedProofs/CosetSurjectiveOfLevi.lean#L351-L383

import Mathlib
import Definitions.hex_b9.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasLenOfLatLen
import Definitions.hex_01.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLeviNormalizesUnipotentRadical
import Definitions.hex_80.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryBlockTriangularLeviPartUnitary
import Definitions.hex_96.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_CosetSurjectiveOfLevi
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.InertCoset
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {σ : L →+* L} {n : ℕ}

theorem GlobalTheory.CompanionTheory.InertCoset.exists_unit_coord {w : Fin n → L} (hσ : ∀ x, Valued.v (σ x) = Valued.v x) (hw : ∀ i, w i ∈ intL L)
    (hww : hf σ w w = 0) {i₀ : Fin n} (hi : Valued.v (w i₀) = 1) : ∃ i, i ≠ i.rev ∧ Valued.v (w i) = 1 := by sorry
