-- Prove2me | Theorems.hex_b3.hex_9e.Thm_P2M_GlobalTheory_T_exists_unitary_mulVec_eq_of_form_eq__0940b4c9ce08
-- name    : P2M_GlobalTheory_T_exists_unitary_mulVec_eq_of_form_eq__0940b4c9ce08
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:33:29.333168+00:00
-- url     : https://prove2.me/theorems/b39e4ac0-c00e-4a6b-a5ae-f25fbb4a3f7a
-- title:
--   P2 M Global Theory T exists unitary mul Vec eq of form eq  0940b4c9ce08: P2 M Global Theory T exists unitary mul Vec eq of form eq  0940b4c9ce08
-- statement:
--   The P2 M Global Theory T exists unitary mul Vec eq of form eq  0940b4c9ce08 construction uses the P2 M Global Theory T exists unitary mul Vec eq of form eq  0940b4c9ce08 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsUnitaryMulVecEqOfFormEqStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsUnitaryMulVecEqOfFormEqStatement.lean#L5-L6

import Mathlib
import Definitions.hex_5c.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnitaryMulVecEqOfFormEq
import Definitions.hex_6c.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnitaryMulVecEqOfFormEqStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_unitary_mulVec_eq_of_form_eq__0940b4c9ce08 : ∀ (E : Type) [Field E] [CharZero E] [StarRing E] (n : ℕ) (J : Matrix (Fin n) (Fin n) E), Jᴴ = J → J.det ≠ 0 → ∀ x y : Fin n → E, star x ⬝ᵥ (J *ᵥ x) = star y ⬝ᵥ (J *ᵥ y) → star x ⬝ᵥ (J *ᵥ x) ≠ 0 → ∃ γ : Matrix (Fin n) (Fin n) E, γᴴ * J * γ = J ∧ γ *ᵥ x = y := by sorry

alias «GlobalTheory».«T».«exists_unitary_mulVec_eq_of_form_eq'» := P2M_GlobalTheory_T_exists_unitary_mulVec_eq_of_form_eq__0940b4c9ce08
