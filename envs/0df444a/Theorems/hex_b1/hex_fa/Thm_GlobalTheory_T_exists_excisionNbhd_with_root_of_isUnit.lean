-- Prove2me | Theorems.hex_b1.hex_fa.Thm_GlobalTheory_T_exists_excisionNbhd_with_root_of_isUnit
-- name    : GlobalTheory.T.exists_excisionNbhd_with_root_of_isUnit
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:30:17.651893+00:00
-- url     : https://prove2.me/theorems/b1fa6aec-1fee-51e9-a334-95724eea37d2
-- title:
--   T: exists excision Nbhd with root of is Unit
-- statement:
--   The T construction uses the exists excision Nbhd with root of is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsExcisionNbhdAdjoinRootStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsExcisionNbhdAdjoinRootStatement.lean#L6-L7

import Mathlib
import Definitions.hex_4d.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExcisionNbhdAdjoinRoot
import Definitions.hex_4c.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExcisionNbhdSelf
import Definitions.hex_96.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExcisionNbhdAdjoinRootStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_excisionNbhd_with_root_of_isUnit : ∀ (A : Type) [CommRing A] (h : A) (q : ℕ), IsUnit (q : A) → ∀ ε r : A, IsUnit ε → ε - r ^ q ∈ Ideal.span {h} → ∃ (A' : Type) (_ : CommRing A') (_ : Algebra A A'), IsExcisionNbhd A A' h ∧ ∃ x : A', algebraMap A A' ε = x ^ q := by sorry
