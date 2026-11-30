-- Prove2me | Theorems.hex_bf.hex_fe.Thm_GlobalTheory_T_lift_all_preserves_degree_and_regularity
-- name    : GlobalTheory.T.lift_all_preserves_degree_and_regularity
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T21:55:15.071323+00:00
-- url     : https://prove2.me/theorems/bffe72b3-6946-50f7-a283-8e589c912443
-- title:
--   T: lift all preserves degree and regularity
-- statement:
--   The T construction uses the lift all preserves degree and regularity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftAllPreservesDegreeAndRegularity.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftAllPreservesDegreeAndRegularity.lean#L7-L8

import Mathlib
import Definitions.hex_b1.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFormalGermOpenAffine
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_77.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftAllPreservesDegreeAndRegularity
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

theorem GlobalTheory.T.lift_all_preserves_degree_and_regularity : ∀ (q l : ℕ) (L : List (ℕ × ℕ)), 2 ≤ q → l.Prime → (∀ p ∈ L, 0 < p.1 ∧ Reg q p.1 p.2) → deg (liftAll q l L) = deg L ∧ ∀ p ∈ liftAll q l L, 0 < p.1 ∧ Reg (q ^ l) p.1 p.2 := by sorry
