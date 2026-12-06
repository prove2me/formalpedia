-- Prove2me | Theorems.hex_74.hex_41.Thm_GlobalTheory_CommutingCapOperators_commute_Eop
-- name    : GlobalTheory.CommutingCapOperators.commute_Eop
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T20:15:58.086621+00:00
-- url     : https://prove2.me/theorems/7441392a-f506-5b26-aa3c-9f9909df900b
-- title:
--   Commuting Cap Operators: commute Eop
-- statement:
--   The Commuting Cap Operators construction uses the commute Eop property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CommuteCap.lean#L12-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CommuteCap.lean#L12-L16

import Mathlib
import Definitions.hex_27.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CoreFinite
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_ff.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommuteCap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CommutingCapOperators
open GlobalTheory.CuspRep
variable {E : Type} [Field E] [NumberField E] [NumberField.IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.CommutingCapOperators.commute_Eop {T : Module.End ℂ (Sm E a)} (h : ∀ X : Lie E a, Commute T (lie E a X))
    (τ : E →+* ℂ) (i j : Fin a) : Commute T (Eop τ i j) := by sorry
