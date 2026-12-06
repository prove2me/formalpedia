-- Prove2me | Theorems.hex_5c.hex_1f.Thm_GlobalTheory_LeviFubini_IntPts_entries_of_mem
-- name    : GlobalTheory.LeviFubini.IntPts.entries_of_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T19:02:38.044984+00:00
-- url     : https://prove2.me/theorems/5c1f1682-768e-5c53-9516-83cd26a7c235
-- title:
--   Int Pts: entries of mem
-- statement:
--   The Int Pts construction uses the entries of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaximalCompactParabolicUnipotentEq.lean#L24-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaximalCompactParabolicUnipotentEq.lean#L24-L28

import Mathlib
import Definitions.hex_66.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UNInjective
import Definitions.hex_32.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCompactSupportTwistedConstantTermSplitPlace
import Definitions.hex_af.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalCompactParabolicUnipotentEq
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

theorem GlobalTheory.LeviFubini.IntPts.entries_of_mem {L : Type} [Field L] {k : ℕ} {O : Subring L} {A : GL (Fin k) L}
    (hA : A ∈ Formalism.UG.GLint (Fin k) O) (i j : Fin k) : A.val i j ∈ O ∧ (A⁻¹).val i j ∈ O := by sorry
