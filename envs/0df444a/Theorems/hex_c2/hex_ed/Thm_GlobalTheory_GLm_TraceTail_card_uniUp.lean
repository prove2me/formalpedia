-- Prove2me | Theorems.hex_c2.hex_ed.Thm_GlobalTheory_GLm_TraceTail_card_uniUp
-- name    : GlobalTheory.GLm.TraceTail.card_uniUp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T20:45:06.680401+00:00
-- url     : https://prove2.me/theorems/c2ed958c-316c-5a07-a67f-402ba19efa68
-- title:
--   Trace Tail: card uni Up
-- statement:
--   The Trace Tail construction uses the card uni Up property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsUnitOfIsUniUp.lean#L31-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsUnitOfIsUniUp.lean#L31-L93

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_63.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsUnitOfIsUniUp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.TraceTail
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.GLm.TraceTail.card_uniUp (N : ℕ) (S : ℕ → Prop) :
    (Finset.univ.filter fun u : Gn g N => IsUniUp (u : Mt g N) ∧
      ∀ b, S b → ∀ a, a < b → entN (u : Mt g N) a b = 0).card =
      g ^ (∑ b ∈ Finset.range N, if S b then 0 else b) := by sorry
