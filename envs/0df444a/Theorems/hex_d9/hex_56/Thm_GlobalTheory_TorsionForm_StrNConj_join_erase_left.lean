-- Prove2me | Theorems.hex_d9.hex_56.Thm_GlobalTheory_TorsionForm_StrNConj_join_erase_left
-- name    : GlobalTheory.TorsionForm.StrNConj.join_erase_left
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T21:56:15.468128+00:00
-- url     : https://prove2.me/theorems/d956898a-41bc-5a68-a733-c5fb1428025a
-- title:
--   Str NConj: join erase left
-- statement:
--   The Str NConj construction uses the join erase left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiberConjugationStripInvariant.lean#L116-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiberConjugationStripInvariant.lean#L116-L126

import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_d0.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapCompStatement
import Definitions.hex_52.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapOneStatement
import Definitions.hex_46.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiberConjugationStripInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.StrNConj
variable {m g : ℕ}

theorem GlobalTheory.TorsionForm.StrNConj.join_erase_left (s : Fin m) (S : Finset (Fin m)) (I : Finset (Fin g)) :
    (join S I).erase (Fin.castAdd g s) = join (S.erase s) I := by sorry
