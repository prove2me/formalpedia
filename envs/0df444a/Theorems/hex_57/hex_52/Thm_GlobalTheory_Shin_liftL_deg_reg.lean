-- Prove2me | Theorems.hex_57.hex_52.Thm_GlobalTheory_Shin_liftL_deg_reg
-- name    : GlobalTheory.Shin.liftL_deg_reg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:31:42.241245+00:00
-- url     : https://prove2.me/theorems/5752a4a2-436f-457d-a5f6-e70c45b738a3
-- title:
--   Shin: lift L deg reg
-- statement:
--   The Shin construction uses the lift L deg reg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftLDegReg.lean#L9-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftLDegReg.lean#L9-L40

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_86.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NotModEqOfLt
import Definitions.hex_cd.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftLDegReg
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
open GlobalTheory GlobalTheory.Shin

theorem GlobalTheory.Shin.liftL_deg_reg : ∀ (q l : ℕ) (L : List (ℕ × ℕ)), 2 ≤ q → 0 < l →
    (∀ p ∈ L, 0 < p.1 ∧ l ∣ p.1 ∧ Reg q p.1 p.2) →
    deg (liftL q l L) = deg L ∧ ∀ p ∈ liftL q l L, 0 < p.1 ∧ Reg (q ^ l) p.1 p.2 := by sorry
