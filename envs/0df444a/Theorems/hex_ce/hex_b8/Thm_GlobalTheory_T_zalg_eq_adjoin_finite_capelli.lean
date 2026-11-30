-- Prove2me | Theorems.hex_ce.hex_b8.Thm_GlobalTheory_T_zalg_eq_adjoin_finite_capelli
-- name    : GlobalTheory.T.zalg_eq_adjoin_finite_capelli
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:09:04.911735+00:00
-- url     : https://prove2.me/theorems/ceb84aa7-ea77-4e21-b18d-c9dc06c972cd
-- title:
--   T: zalg eq adjoin finite capelli
-- statement:
--   The T construction uses the zalg eq adjoin finite capelli property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZalgEqAdjoinFiniteCapelliStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZalgEqAdjoinFiniteCapelliStatement.lean#L8-L9

import Mathlib
import Definitions.hex_c7.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZalgEqAdjoinFiniteCapelli
import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_0c.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QdetPolyMapMonic
import Definitions.hex_78.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZalgEqAdjoinFiniteCapelliStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.zalg_eq_adjoin_finite_capelli : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (b : ℕ), ∃ T : Finset (Module.End ℂ (Sm E b)), (∀ t ∈ T, ∃ (τ : E →+* ℂ) (u : ℂ), t = cap τ u) ∧ Zalg E b = Algebra.adjoin ℂ (T : Set (Module.End ℂ (Sm E b))) := by sorry
