-- Prove2me | Theorems.hex_74.hex_d2.Thm_GlobalTheory_GLm_Shuffle_key_mono
-- name    : GlobalTheory.GLm.Shuffle.key_mono
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:41:23.886371+00:00
-- url     : https://prove2.me/theorems/74d259b6-b58d-5c37-a57d-1a21663224ba
-- title:
--   Shuffle: key mono
-- statement:
--   The Shuffle construction uses the key mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsUniqueShuffle.lean#L65-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsUniqueShuffle.lean#L65-L72

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_81.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsColReduced
import Definitions.hex_a0.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniqueShuffle
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm Formalism.L2.DIV GlobalTheory.FinGL.Bruhat
open scoped Classical
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.Shuffle
variable {g : ℕ} [Fact g.Prime] {n : ℕ}

theorem GlobalTheory.GLm.Shuffle.key_mono {a : ℕ} {σ : Equiv.Perm (Fin n)} {S : Fin n → Prop} (hS : ∀ r, S r ↔ (σ.symm r : ℕ) < a)
    (hσ : ∀ i j : Fin n, i < j → ((j : ℕ) < a ∨ a ≤ (i : ℕ)) → σ i < σ j) : Monotone (key S ∘ σ) := by sorry
