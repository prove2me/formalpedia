-- Prove2me | Theorems.hex_d9.hex_94.Thm_GlobalTheory_CompanionTheory_InertLen_exists_gen
-- name    : GlobalTheory.CompanionTheory.InertLen.exists_gen
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-24T17:02:35.921623+00:00
-- url     : https://prove2.me/theorems/d994e294-bc67-4552-aba0-800957cda0dd
-- title:
--   Inert Len: exists gen
-- statement:
--   The Inert Len construction uses the exists gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/TwistedProofs/PointwiseOfSpanHeisenberg.lean#L74-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/TwistedProofs/PointwiseOfSpanHeisenberg.lean#L74-L91

import Mathlib
import Definitions.hex_b9.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasLenOfLatLen
import Definitions.hex_c3.hex_09.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_PointwiseOfSpanHeisenberg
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.InertLen
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]

theorem GlobalTheory.CompanionTheory.InertLen.exists_gen {ϖ : L} (hϖ : Valued.v ϖ = WithZero.exp (-1 : ℤ)) {N : ℕ} (A : ℕ) (f₁ f₂ : Fin N → L) :
    ∃ y : L, WithZero.exp (A : ℤ) ≤ Valued.v y ∧ (∀ i, Valued.v (f₁ i) ≤ Valued.v y) ∧
      (∀ i, Valued.v (f₂ i) ≤ Valued.v y) ∧
      (Valued.v y = WithZero.exp (A : ℤ) ∨ (∃ i, Valued.v y = Valued.v (f₁ i)) ∨ ∃ i, Valued.v y = Valued.v (f₂ i)) := by sorry
