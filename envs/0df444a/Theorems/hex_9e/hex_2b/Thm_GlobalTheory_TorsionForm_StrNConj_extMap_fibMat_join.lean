-- Prove2me | Theorems.hex_9e.hex_2b.Thm_GlobalTheory_TorsionForm_StrNConj_extMap_fibMat_join
-- name    : GlobalTheory.TorsionForm.StrNConj.extMap_fibMat_join
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T21:56:15.325895+00:00
-- url     : https://prove2.me/theorems/9e2bc5f7-7609-5923-bc70-0841dea91903
-- title:
--   Str NConj: ext Map fib Mat join
-- statement:
--   The Str NConj construction uses the ext Map fib Mat join property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiberConjugationStripInvariant.lean#L262-L273
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiberConjugationStripInvariant.lean#L262-L273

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

theorem GlobalTheory.TorsionForm.StrNConj.extMap_fibMat_join (a : Matrix (Fin g) (Fin g) ℂ) (v : Ext (n + n + g))
    (S : Finset (Fin (n + n))) (I : Finset (Fin g)) :
    extMap (fibMat n a) v (join S I) =
      ∑ J, v (join S J) * genProd (fibMat n a) (join ∅ J) (join ∅ I) := by sorry
