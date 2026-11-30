-- Prove2me | Theorems.hex_cc.hex_19.Thm_P2M_GlobalTheory_T_addValuation_natCast_eq_padicValNat__a9f157d39222
-- name    : P2M_GlobalTheory_T_addValuation_natCast_eq_padicValNat__a9f157d39222
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T22:50:08.602334+00:00
-- url     : https://prove2.me/theorems/cc19a55d-3a82-4be0-85e6-c02abef4cf6b
-- title:
--   P2 M Global Theory T add Valuation nat Cast eq padic Val Nat  a9f157d39222: P2 M Global Theory T add Valuation nat Cast eq padic Val Nat  a9f157d39222
-- statement:
--   The P2 M Global Theory T add Valuation nat Cast eq padic Val Nat  a9f157d39222 construction uses the P2 M Global Theory T add Valuation nat Cast eq padic Val Nat  a9f157d39222 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AddValuationNatCastEqPadicValNatStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AddValuationNatCastEqPadicValNatStatement.lean#L5-L6

import Mathlib
import Definitions.hex_d0.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AddValuationNatCastEqPadicValNat
import Mathlib
import Definitions.hex_3b.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AddValuationNatCastEqPadicValNatStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_addValuation_natCast_eq_padicValNat__a9f157d39222 : ∀ (C : Type) [Field C] [CharZero C] (v : AddValuation C (WithTop ℝ)) (p : ℕ), p.Prime → v (p : C) = 1 → ∀ n : ℕ, n ≠ 0 → v (n : C) = (((padicValNat p n : ℕ) : ℝ) : WithTop ℝ) := by sorry

alias «GlobalTheory».«T».«addValuation_natCast_eq_padicValNat'» := P2M_GlobalTheory_T_addValuation_natCast_eq_padicValNat__a9f157d39222
