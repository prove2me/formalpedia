-- Prove2me | Theorems.hex_50.hex_d0.Thm_GlobalTheory_T_deg_liftL_and_reg_pow
-- name    : GlobalTheory.T.deg_liftL_and_reg_pow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:02:08.394281+00:00
-- url     : https://prove2.me/theorems/50d00bb6-f10e-42e7-a88f-3e5dd9ade9f5
-- title:
--   T: deg lift L and reg pow
-- statement:
--   The T construction uses the deg lift L and reg pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftLDegRegStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftLDegRegStatement.lean#L7-L8

import Mathlib
import Definitions.hex_cd.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftLDegReg
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_48.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftLDegRegStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.deg_liftL_and_reg_pow : ∀ (q l : ℕ) (L : List (ℕ × ℕ)), 2 ≤ q → 0 < l → (∀ p ∈ L, 0 < p.1 ∧ l ∣ p.1 ∧ Reg q p.1 p.2) → deg (liftL q l L) = deg L ∧ ∀ p ∈ liftL q l L, 0 < p.1 ∧ Reg (q ^ l) p.1 p.2 := by sorry
