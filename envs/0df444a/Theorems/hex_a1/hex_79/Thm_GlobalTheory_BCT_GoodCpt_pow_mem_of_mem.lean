-- Prove2me | Theorems.hex_a1.hex_79.Thm_GlobalTheory_BCT_GoodCpt_pow_mem_of_mem
-- name    : GlobalTheory.BCT.GoodCpt.pow_mem_of_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:08:04.078389+00:00
-- url     : https://prove2.me/theorems/a179595b-3baf-5a22-a9fb-45fe8ff29178
-- title:
--   Good Cpt: pow mem of mem
-- statement:
--   The Good Cpt construction uses the pow mem of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentraliserCompactPartLeIntegralAlmostAll.lean#L15-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentraliserCompactPartLeIntegralAlmostAll.lean#L15-L23

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_85.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalPointsIntegralAlmostAll
import Definitions.hex_f6.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqSumPowOfCommuteStatement
import Definitions.hex_68.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EntryMemSubringOfTraceGramUnitStatement
import Definitions.hex_d6.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetTracePowGramNeZeroStatement
import Definitions.hex_2b.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceMemOfPowBddStatement
import Definitions.hex_75.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedEntriesOfIsCompactClosureZpowersUnitaryStatement
import Definitions.hex_1c.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentraliserCompactPartLeIntegralAlmostAll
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
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.GoodCpt

theorem GlobalTheory.BCT.GoodCpt.pow_mem_of_mem {K : Type} [Field K] (O : Subring K) {n : ℕ} (M : Matrix (Fin n) (Fin n) K)
    (hM : ∀ i j, M i j ∈ O) : ∀ k : ℕ, ∀ i j, (M ^ k) i j ∈ O := by sorry
