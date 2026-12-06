-- Prove2me | Theorems.hex_cf.hex_f5.Thm_GlobalTheory_T_conj_zpowers_entries_valued_bounded_of_compact_closure
-- name    : GlobalTheory.T.conj_zpowers_entries_valued_bounded_of_compact_closure
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:46:36.910913+00:00
-- url     : https://prove2.me/theorems/cff5d735-e935-5e12-b49e-1c1be2d6e094
-- title:
--   T: conj zpowers entries valued bounded of compact closure
-- statement:
--   The T construction uses the conj zpowers entries valued bounded of compact closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjZpowersEntriesValuedBoundedOfCompactClosureStatement.lean#L10-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjZpowersEntriesValuedBoundedOfCompactClosureStatement.lean#L10-L14

import Mathlib
import Definitions.hex_1a.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjZpowersEntriesValuedBoundedOfCompactClosure
import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_bc.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjZpowersEntriesValuedBoundedOfCompactClosureStatement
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

theorem GlobalTheory.T.conj_zpowers_entries_valued_bounded_of_compact_closure : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (w : Pl E) (t g : UL n w),
    IsCompact (closure (Subgroup.zpowers t : Set (UL n w))) →
    ∃ B : WithZero (Multiplicative ℤ), ∀ (k : ℤ) (i j : Fin n),
      Valued.v ((((g⁻¹ * t ^ k * g : UL n w) : GLw n w) : Matrix (Fin n) (Fin n) (w.adicCompletion E)) i j) ≤ B := by sorry
