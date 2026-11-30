-- Prove2me | Theorems.hex_77.hex_50.Thm_GlobalTheory_hform_exists_unit_value
-- name    : GlobalTheory.hform_exists_unit_value
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:11:02.301599+00:00
-- url     : https://prove2.me/theorems/7750a4a1-a232-56f9-a4e1-d0dfabcb1c60
-- title:
--   Global Theory: hform exists unit value
-- statement:
--   The Global Theory construction uses the hform exists unit value property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianFormHasUnitVector.lean#L7-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianFormHasUnitVector.lean#L7-L82

import Mathlib
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_ab.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFormHasUnitVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory

theorem GlobalTheory.hform_exists_unit_value {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n]
    [Nonempty n] (τ : R →+* R) (H H' : Matrix n n R) (p w v : R) (hinv : ∀ a, τ (τ a) = a)
    (hw : w + τ w = 1) (hwv : (w - τ w) * v = 1) (hH : Formalism.UG.cT τ H = H) (hHH' : H * H' = 1)
    (hloc : ∀ a, τ a = a → (¬ ∃ s, a = p * s) → IsUnit a) (hp : ¬ ∃ s, p * s = 1) :
    ∃ e : n → R, IsUnit (Formalism.UG.hform τ H e e) := by sorry
