-- Prove2me | Theorems.hex_62.hex_47.Thm_GlobalTheory_TorsionForm_StrNConj_natAdd_mem_join
-- name    : GlobalTheory.TorsionForm.StrNConj.natAdd_mem_join
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T21:56:27.260152+00:00
-- url     : https://prove2.me/theorems/624789e7-2827-5527-87e5-a6a94c8b704b
-- title:
--   Str NConj: nat Add mem join
-- statement:
--   The Str NConj construction uses the nat Add mem join property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiberConjugationStripInvariant.lean#L68-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiberConjugationStripInvariant.lean#L68-L75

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

theorem GlobalTheory.TorsionForm.StrNConj.natAdd_mem_join (S : Finset (Fin m)) (I : Finset (Fin g)) (j : Fin g) :
    Fin.natAdd m j ∈ join S I ↔ j ∈ I := by sorry
