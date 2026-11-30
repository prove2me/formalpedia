-- Prove2me | Theorems.hex_9b.hex_82.Thm_GlobalTheory_TorsionForm_StrNConj_mem_join
-- name    : GlobalTheory.TorsionForm.StrNConj.mem_join
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T21:56:09.559179+00:00
-- url     : https://prove2.me/theorems/9b820e67-c11f-5c92-84c8-a9e46d35460d
-- title:
--   Str NConj: mem join
-- statement:
--   The Str NConj construction uses the mem join property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiberConjugationStripInvariant.lean#L55-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiberConjugationStripInvariant.lean#L55-L57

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

theorem GlobalTheory.TorsionForm.StrNConj.mem_join (S : Finset (Fin m)) (I : Finset (Fin g)) (x : Fin (m + g)) :
    x ∈ join S I ↔ (∃ s ∈ S, x = Fin.castAdd g s) ∨ (∃ j ∈ I, x = Fin.natAdd m j) := by sorry
