-- Prove2me | Theorems.hex_95.hex_08.Thm_GlobalTheory_TorsionForm_StrNConj_genProd_insert
-- name    : GlobalTheory.TorsionForm.StrNConj.genProd_insert
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T21:56:27.809386+00:00
-- url     : https://prove2.me/theorems/9508ee27-f83c-5f0b-bc22-45cb40ea3755
-- title:
--   Str NConj: gen Prod insert
-- statement:
--   The Str NConj construction uses the gen Prod insert property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiberConjugationStripInvariant.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiberConjugationStripInvariant.lean#L13-L18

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

theorem GlobalTheory.TorsionForm.StrNConj.genProd_insert {m : ℕ} (φ : Matrix (Fin m) (Fin m) ℂ) (i : Fin m) (T : Finset (Fin m))
    (h : ∀ x ∈ T, i < x) : genProd φ (insert i T) = ∑ k, φ i k • wedge k (genProd φ T) := by sorry
