-- Prove2me | Theorems.hex_be.hex_a1.Thm_GlobalTheory_MinorFrame_eval_genDetChar
-- name    : GlobalTheory.MinorFrame.eval_genDetChar
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T22:02:56.541553+00:00
-- url     : https://prove2.me/theorems/bea11e71-8848-487e-88bc-8ec7d8955fef
-- title:
--   Minor Frame: eval gen Det Char
-- statement:
--   The Minor Frame construction uses the eval gen Det Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ColSubEqDetCharSmulOfMemInv.lean#L29-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ColSubEqDetCharSmulOfMemInv.lean#L29-L36

import Mathlib
import Definitions.hex_a7.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdMinorsMemInv
import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
import Definitions.hex_cc.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColSubEqDetCharSmulOfMemInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Classical
noncomputable section
open GlobalTheory GlobalTheory.MinorFrame
open MvPolynomial
variable {ι : Type} [Fintype ι]

theorem GlobalTheory.MinorFrame.eval_genDetChar {a : ℕ} (n : ι → ℕ) (g : ι → Matrix (Fin a) (Fin a) ℂ) :
    eval (fun x : ι × Fin a × Fin a => g x.1 x.2.1 x.2.2) (genDetChar a n) = detChar n g := by sorry
