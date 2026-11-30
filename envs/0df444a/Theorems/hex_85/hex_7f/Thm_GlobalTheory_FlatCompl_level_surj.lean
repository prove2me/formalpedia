-- Prove2me | Theorems.hex_85.hex_7f.Thm_GlobalTheory_FlatCompl_level_surj
-- name    : GlobalTheory.FlatCompl.level_surj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:23:34.370718+00:00
-- url     : https://prove2.me/theorems/857f751a-6371-49aa-91b7-8d6916542433
-- title:
--   Flat Compl: level surj
-- statement:
--   The Flat Compl construction uses the level surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FlatWachLetterRingCompletionOfDenseSaturated.lean#L25-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FlatWachLetterRingCompletionOfDenseSaturated.lean#L25-L40

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_67.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FlatWachLetterRingCompletionOfDenseSaturated
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions
open GlobalTheory
open GlobalTheory.FlatCompl
variable {A R E : Type} [CommRing A] [CommRing R] [CommRing E] [Algebra A R] [Algebra A E]
  [Algebra R E] [IsScalarTower A R E]
variable (s : A) [IsLocalization.Away s R] (p : ℕ)

theorem GlobalTheory.FlatCompl.level_surj
    (hd : ∀ (x : E) (k : ℕ), ∃ (a : A) (m : ℕ),
      x * algebraMap A E (s ^ m) - algebraMap A E a ∈ Ideal.span {(p : E) ^ k})
    (n : ℕ) (e : E) : ∃ r : R, algebraMap R E r - e ∈ Ideal.span {(p : E) ^ n} := by sorry
