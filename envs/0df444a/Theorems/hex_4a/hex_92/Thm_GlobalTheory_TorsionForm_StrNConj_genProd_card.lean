-- Prove2me | Theorems.hex_4a.hex_92.Thm_GlobalTheory_TorsionForm_StrNConj_genProd_card
-- name    : GlobalTheory.TorsionForm.StrNConj.genProd_card
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T21:56:09.669137+00:00
-- url     : https://prove2.me/theorems/4a9202ba-4344-5212-9af7-14a3ba598896
-- title:
--   Str NConj: gen Prod card
-- statement:
--   The Str NConj construction uses the gen Prod card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiberConjugationStripInvariant.lean#L30-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiberConjugationStripInvariant.lean#L30-L50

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

theorem GlobalTheory.TorsionForm.StrNConj.genProd_card {m : ℕ} (φ : Matrix (Fin m) (Fin m) ℂ) (T : Finset (Fin m)) :
    ∀ T' : Finset (Fin m), genProd φ T T' ≠ 0 → T'.card = T.card := by sorry
