-- Prove2me | Theorems.hex_88.hex_6c.Thm_GlobalTheory_FiltrationEquivalenceRelation_act_eq
-- name    : GlobalTheory.FiltrationEquivalenceRelation.act_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:13:17.305125+00:00
-- url     : https://prove2.me/theorems/886ce61f-1879-53b3-a2d3-0fa2417b00fa
-- title:
--   Filtration Equivalence Relation: act eq
-- statement:
--   The Filtration Equivalence Relation construction uses the act eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOrthSucc.lean#L1172-L1177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOrthSucc.lean#L1172-L1177

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_7f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOrthSucc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FiltrationEquivalenceRelation
open Formalism.BasicNotions.TH
open scoped InnerProductSpace
variable {p q : ℕ}

theorem GlobalTheory.FiltrationEquivalenceRelation.act_eq {V : Type} [AddCommGroup V] [Module ℂ V] (act : Mat p q →ₗ[ℂ] Module.End ℂ V)
    (Z : Mat p q) (x : V) : act Z x = ∑ a, ∑ b, Z a b • act (Eab a b) x := by sorry
