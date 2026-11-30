-- Prove2me | Theorems.hex_8e.hex_74.Thm_GlobalTheory_FlatTypeOneOne_per_flatOf
-- name    : GlobalTheory.FlatTypeOneOne.per_flatOf
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:34:49.094307+00:00
-- url     : https://prove2.me/theorems/8e749c8b-24db-4bd7-a430-b3ff6238734d
-- title:
--   Flat Type One One: per flat Of
-- statement:
--   The Flat Type One One construction uses the per flat Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatFormTypeOneOne.lean#L31-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatFormTypeOneOne.lean#L31-L40

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_21.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormTypeOneOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
open GlobalTheory GlobalTheory.FlatTypeOneOne

theorem GlobalTheory.FlatTypeOneOne.per_flatOf {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : GlobalTheory.IsSiegel τ)
    (z : Fin g → ℂ) : per τ (flatOf τ z) = z := by sorry
