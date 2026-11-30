-- Prove2me | Theorems.hex_77.hex_dd.Thm_GlobalTheory_TorsionForm_StrNConj_fibMat_castAdd
-- name    : GlobalTheory.TorsionForm.StrNConj.fibMat_castAdd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T21:56:15.288619+00:00
-- url     : https://prove2.me/theorems/77ddb33e-9843-55a8-a0fb-bef2837393fb
-- title:
--   Str NConj: fib Mat cast Add
-- statement:
--   The Str NConj construction uses the fib Mat cast Add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiberConjugationStripInvariant.lean#L133-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiberConjugationStripInvariant.lean#L133-L137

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

theorem GlobalTheory.TorsionForm.StrNConj.fibMat_castAdd (a : Matrix (Fin g) (Fin g) ℂ) (s : Fin (n + n)) (k : Fin (n + n + g)) :
    fibMat n a (Fin.castAdd g s) k = if k = Fin.castAdd g s then 1 else 0 := by sorry
