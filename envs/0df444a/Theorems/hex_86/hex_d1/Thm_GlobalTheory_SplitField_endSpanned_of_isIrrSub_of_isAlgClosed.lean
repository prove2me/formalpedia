-- Prove2me | Theorems.hex_86.hex_d1.Thm_GlobalTheory_SplitField_endSpanned_of_isIrrSub_of_isAlgClosed
-- name    : GlobalTheory.SplitField.endSpanned_of_isIrrSub_of_isAlgClosed
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:09:53.41636+00:00
-- url     : https://prove2.me/theorems/86d1bef3-01cf-5aa6-9ba4-a71af3cd60d1
-- title:
--   Split Field: end Spanned of is Irr Sub of is Alg Closed
-- statement:
--   The Split Field construction uses the end Spanned of is Irr Sub of is Alg Closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EndSpannedOfIsIrrSubOfIsAlgClosed.lean#L8-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EndSpannedOfIsIrrSubOfIsAlgClosed.lean#L8-L68

import Mathlib
import Definitions.hex_b3.hex_41.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MapMulVecMemOfMemSpan
import Definitions.hex_40.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanRepMatrixEqTopOfAbsIrreducible
import Definitions.hex_0b.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EndSpannedOfIsIrrSubOfIsAlgClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.SplitField
open GlobalTheory GlobalTheory.SplitField

theorem GlobalTheory.SplitField.endSpanned_of_isIrrSub_of_isAlgClosed :
    ∀ {Γ E : Type} [Group Γ] [Field E] [IsAlgClosed E] {a : ℕ} (σ : Γ →* GL (Fin a) E)
      (U : Submodule E (Fin a → E)), IsIrrSub σ U → EndSpanned σ U := by sorry
