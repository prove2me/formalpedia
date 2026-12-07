-- Prove2me | Theorems.hex_6d.hex_54.Thm_GlobalTheory_T_modulus_levi_maximal_compact_one
-- name    : GlobalTheory.T.modulus_levi_maximal_compact_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:07:45.831394+00:00
-- url     : https://prove2.me/theorems/6d54e567-4f3d-550a-9027-b404d2f44fb5
-- title:
--   T: modulus levi maximal compact one
-- statement:
--   The T construction uses the modulus levi maximal compact one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModulusLeviMaximalCompactOneStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModulusLeviMaximalCompactOneStatement.lean#L9-L10

import Mathlib
import Definitions.hex_51.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModulusLeviMaximalCompactOne
import Mathlib
import Definitions.hex_66.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UNInjective
import Definitions.hex_c3.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModulusLeviMaximalCompactOneStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.modulus_levi_maximal_compact_one : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (a b : ℕ) (w : Pl E) (m : GLw a w × GLw b w), m.1 ∈ GlobalTheory.LFun.KGL w a → m.2 ∈ GlobalTheory.LFun.KGL w b → GlobalTheory.SmGL.deltaHalf (w.adicCompletion E) (GlobalTheory.SmGL.Two (Fin a) (Fin b)) (GlobalTheory.SmGL.leviTwo (w.adicCompletion E) (Fin a) (Fin b) m) = 1 := by sorry
