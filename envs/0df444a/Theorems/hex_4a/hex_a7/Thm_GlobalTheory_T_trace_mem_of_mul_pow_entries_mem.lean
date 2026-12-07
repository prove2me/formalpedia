-- Prove2me | Theorems.hex_4a.hex_a7.Thm_GlobalTheory_T_trace_mem_of_mul_pow_entries_mem
-- name    : GlobalTheory.T.trace_mem_of_mul_pow_entries_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:02:55.899298+00:00
-- url     : https://prove2.me/theorems/4aa71fa9-b9d8-5076-9eee-b4f61967c8af
-- title:
--   T: trace mem of mul pow entries mem
-- statement:
--   The T construction uses the trace mem of mul pow entries mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceMemOfPowBddStatement.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceMemOfPowBddStatement.lean#L10-L13

import Mathlib
import Definitions.hex_4a.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceMemOfPowBdd
import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_85.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalPointsIntegralAlmostAll
import Definitions.hex_2b.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceMemOfPowBddStatement
import Theorems.hex_fd.hex_09.Thm_GlobalTheory_GalOfCusp_IsConjDual_trace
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

theorem GlobalTheory.T.trace_mem_of_mul_pow_entries_mem : ∀ (E : Type) [Field E] [NumberField E] (w : Pl E) (n : ℕ)
    (y : Matrix (Fin n) (Fin n) (w.adicCompletion E)) (a : w.adicCompletion E), a ≠ 0 →
    (∀ k : ℕ, ∀ i j, a * (y ^ k) i j ∈ Ov E w) → y.trace ∈ Ov E w := by sorry
