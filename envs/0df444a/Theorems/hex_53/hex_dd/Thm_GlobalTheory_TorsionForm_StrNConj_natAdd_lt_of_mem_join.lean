-- Prove2me | Theorems.hex_53.hex_dd.Thm_GlobalTheory_TorsionForm_StrNConj_natAdd_lt_of_mem_join
-- name    : GlobalTheory.TorsionForm.StrNConj.natAdd_lt_of_mem_join
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T21:56:16.023008+00:00
-- url     : https://prove2.me/theorems/53dd87c9-23e0-5797-95ab-43d3677e7232
-- title:
--   Str NConj: nat Add lt of mem join
-- statement:
--   The Str NConj construction uses the nat Add lt of mem join property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiberConjugationStripInvariant.lean#L149-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiberConjugationStripInvariant.lean#L149-L158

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
variable {n g : ℕ}

theorem GlobalTheory.TorsionForm.StrNConj.natAdd_lt_of_mem_join (j : Fin g) (J : Finset (Fin g)) (hj : ∀ x ∈ J, j < x) :
    ∀ x ∈ join (∅ : Finset (Fin (n + n))) J, Fin.natAdd (n + n) j < x := by sorry
