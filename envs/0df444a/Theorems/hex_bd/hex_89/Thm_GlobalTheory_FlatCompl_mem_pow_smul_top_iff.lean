-- Prove2me | Theorems.hex_bd.hex_89.Thm_GlobalTheory_FlatCompl_mem_pow_smul_top_iff
-- name    : GlobalTheory.FlatCompl.mem_pow_smul_top_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:23:33.718594+00:00
-- url     : https://prove2.me/theorems/bd890966-87e6-5f4f-ba17-9da111a51ed9
-- title:
--   Flat Compl: mem pow smul top iff
-- statement:
--   The Flat Compl construction uses the mem pow smul top iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FlatWachLetterRingCompletionOfDenseSaturated.lean#L13-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FlatWachLetterRingCompletionOfDenseSaturated.lean#L13-L21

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

theorem GlobalTheory.FlatCompl.mem_pow_smul_top_iff (p : ℕ) (n : ℕ) (e : E) :
    e ∈ ((Ideal.span {(p : R)}) ^ n • ⊤ : Submodule R E) ↔ e ∈ Ideal.span {(p : E) ^ n} := by sorry
