-- Prove2me | Theorems.hex_cb.hex_f9.Thm_GlobalTheory_LeviFubini_IntPts_blk_entries
-- name    : GlobalTheory.LeviFubini.IntPts.blk_entries
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T19:02:46.84571+00:00
-- url     : https://prove2.me/theorems/cbf9e6ae-8607-5c05-af53-a3b9775625b8
-- title:
--   Int Pts: blk entries
-- statement:
--   The Int Pts construction uses the blk entries property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaximalCompactParabolicUnipotentEq.lean#L30-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaximalCompactParabolicUnipotentEq.lean#L30-L43

import Mathlib
import Definitions.hex_66.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UNInjective
import Definitions.hex_32.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCompactSupportTwistedConstantTermSplitPlace
import Definitions.hex_af.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalCompactParabolicUnipotentEq
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.LeviFubini GlobalTheory.LeviFubini.IntPts
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.LeviFubini.IntPts.blk_entries {a b n : ℕ} (h : a + b = n) (w : Pl E) (O : Subring (w.adicCompletion E))
    (m : GLw a w × GLw b w) (X : Matrix (Fin a) (Fin b) (w.adicCompletion E))
    (h1 : ∀ i j, m.1.val i j ∈ O) (h2 : ∀ i j, m.2.val i j ∈ O) (hX : ∀ i j, X i j ∈ O) (i j : Fin n) :
    (blk h w m X).val i j ∈ O := by sorry
