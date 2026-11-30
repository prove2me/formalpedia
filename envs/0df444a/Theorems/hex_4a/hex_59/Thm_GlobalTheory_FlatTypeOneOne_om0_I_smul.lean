-- Prove2me | Theorems.hex_4a.hex_59.Thm_GlobalTheory_FlatTypeOneOne_om0_I_smul
-- name    : GlobalTheory.FlatTypeOneOne.om0_I_smul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:34:45.058942+00:00
-- url     : https://prove2.me/theorems/4a592573-9489-4da3-8d78-d202ce03a5df
-- title:
--   Flat Type One One: om0 I smul
-- statement:
--   The Flat Type One One construction uses the om0 I smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatFormTypeOneOne.lean#L113-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatFormTypeOneOne.lean#L113-L121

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

theorem GlobalTheory.FlatTypeOneOne.om0_I_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {g : ℕ} {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ} (hτ : IsPeriodMap B τ) :
    ∀ P ∈ cov B g, ∀ v w : Pt E g,
      om0 τ P ![Complex.I • v, Complex.I • w] = om0 τ P ![v, w] := by sorry
