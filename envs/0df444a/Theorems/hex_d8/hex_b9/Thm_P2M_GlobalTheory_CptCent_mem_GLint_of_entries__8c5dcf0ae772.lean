-- Prove2me | Theorems.hex_d8.hex_b9.Thm_P2M_GlobalTheory_CptCent_mem_GLint_of_entries__8c5dcf0ae772
-- name    : P2M_GlobalTheory_CptCent_mem_GLint_of_entries__8c5dcf0ae772
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T21:14:53.041932+00:00
-- url     : https://prove2.me/theorems/d8b9ec5f-3ab4-5859-9d0b-fd75efbb6eb8
-- title:
--   P2 M Global Theory Cpt Cent mem GLint of entries  8c5dcf0ae772: P2 M Global Theory Cpt Cent mem GLint of entries  8c5dcf0ae772
-- statement:
--   The P2 M Global Theory Cpt Cent mem GLint of entries  8c5dcf0ae772 construction uses the P2 M Global Theory Cpt Cent mem GLint of entries  8c5dcf0ae772 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactPartCentralizerLeConjIntegralUnitary.lean#L13-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactPartCentralizerLeConjIntegralUnitary.lean#L13-L23

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_bc.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjZpowersEntriesValuedBoundedOfCompactClosureStatement
import Definitions.hex_36.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemIntegralOfCommuteSeparableReductionStatement
import Definitions.hex_9d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactPartCentralizerLeConjIntegralUnitary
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
open GlobalTheory GlobalTheory.CptCent

theorem P2M_GlobalTheory_CptCent_mem_GLint_of_entries__8c5dcf0ae772 {K : Type} [Field K] {n : ℕ} (O : Subring K) (g : GL (Fin n) K)
    (h1 : ∀ a b, g.val a b ∈ O) (h2 : ∀ a b, (g⁻¹).val a b ∈ O) : g ∈ Formalism.UG.GLint (Fin n) O := by sorry

alias «GlobalTheory».«CptCent».«mem_GLint_of_entries'» := P2M_GlobalTheory_CptCent_mem_GLint_of_entries__8c5dcf0ae772
