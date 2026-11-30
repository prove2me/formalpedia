-- Prove2me | Theorems.hex_ba.hex_e9.Thm_GlobalTheory_TorsionForm_StrNConj_extMap_single
-- name    : GlobalTheory.TorsionForm.StrNConj.extMap_single
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T21:56:10.192574+00:00
-- url     : https://prove2.me/theorems/bae92d44-bf97-5667-837e-3a97f945af29
-- title:
--   Str NConj: ext Map single
-- statement:
--   The Str NConj construction uses the ext Map single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiberConjugationStripInvariant.lean#L255-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiberConjugationStripInvariant.lean#L255-L260

import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_d0.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapCompStatement
import Definitions.hex_52.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapOneStatement
import Definitions.hex_46.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiberConjugationStripInvariant
import Theorems.hex_03.hex_03.Thm_GlobalTheory_ExtFunctor_extMap_single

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

theorem GlobalTheory.TorsionForm.StrNConj.extMap_single {m : ℕ} (φ : Matrix (Fin m) (Fin m) ℂ) (T : Finset (Fin m)) :
    extMap φ (Pi.single T 1) = genProd φ T := by sorry
