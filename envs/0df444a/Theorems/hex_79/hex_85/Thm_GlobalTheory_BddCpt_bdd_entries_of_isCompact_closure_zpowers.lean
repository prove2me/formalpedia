-- Prove2me | Theorems.hex_79.hex_85.Thm_GlobalTheory_BddCpt_bdd_entries_of_isCompact_closure_zpowers
-- name    : GlobalTheory.BddCpt.bdd_entries_of_isCompact_closure_zpowers
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:25:56.434842+00:00
-- url     : https://prove2.me/theorems/798500f1-6a74-5e59-bc63-9536d053a193
-- title:
--   Bdd Cpt: bdd entries of is Compact closure zpowers
-- statement:
--   The Bdd Cpt construction uses the bdd entries of is Compact closure zpowers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundedEntriesOfIsCompactClosureZpowersUnitary.lean#L10-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundedEntriesOfIsCompactClosureZpowersUnitary.lean#L10-L31

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_85.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalPointsIntegralAlmostAll
import Definitions.hex_14.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedEntriesOfIsCompactClosureZpowersUnitary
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
open GlobalTheory GlobalTheory.BddCpt

theorem GlobalTheory.BddCpt.bdd_entries_of_isCompact_closure_zpowers : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (w : Pl E) (t : UL n w),
    IsCompact (closure (Subgroup.zpowers t : Set (UL n w))) →
    ∃ a : w.adicCompletion E, a ≠ 0 ∧ ∀ k : ℤ, ∀ i j, a * (t ^ k).1.1 i j ∈ Ov E w := by sorry
