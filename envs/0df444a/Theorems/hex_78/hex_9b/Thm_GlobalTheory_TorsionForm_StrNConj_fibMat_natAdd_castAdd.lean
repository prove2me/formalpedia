-- Prove2me | Theorems.hex_78.hex_9b.Thm_GlobalTheory_TorsionForm_StrNConj_fibMat_natAdd_castAdd
-- name    : GlobalTheory.TorsionForm.StrNConj.fibMat_natAdd_castAdd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T21:56:14.897327+00:00
-- url     : https://prove2.me/theorems/789b0772-34bb-5450-9420-1b56dc13073c
-- title:
--   Str NConj: fib Mat nat Add cast Add
-- statement:
--   The Str NConj construction uses the fib Mat nat Add cast Add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiberConjugationStripInvariant.lean#L139-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiberConjugationStripInvariant.lean#L139-L141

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

theorem GlobalTheory.TorsionForm.StrNConj.fibMat_natAdd_castAdd (a : Matrix (Fin g) (Fin g) ℂ) (j : Fin g) (s : Fin (n + n)) :
    fibMat n a (Fin.natAdd (n + n) j) (Fin.castAdd g s) = 0 := by sorry
