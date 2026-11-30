-- Prove2me | Theorems.hex_ac.hex_c7.Thm_GlobalTheory_FiniteOrderUnipotent_kill_geom
-- name    : GlobalTheory.FiniteOrderUnipotent.kill_geom
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:31:59.231297+00:00
-- url     : https://prove2.me/theorems/acc72164-8750-4b97-843d-f0e6615dc805
-- title:
--   Finite Order Unipotent: kill geom
-- statement:
--   The Finite Order Unipotent construction uses the kill geom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteOrderUnipotentAutDivisiblePrimaryEqId.lean#L216-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteOrderUnipotentAutDivisiblePrimaryEqId.lean#L216-L220

import Mathlib
import Definitions.hex_7b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOrderUnipotentAutDivisiblePrimaryEqId
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open GlobalTheory.FiniteOrderUnipotent
open Finset
variable {A : Type} [AddCommGroup A]

theorem GlobalTheory.FiniteOrderUnipotent.kill_geom {g r : ℕ} (C : AddMonoid.End A) (s : ℕ)
    (h : ∀ x : A, g • x = 0 → ((C - 1) ^ r) x = 0) :
    ∀ x : A, g • x = 0 → ((C ^ s - 1) ^ r) x = 0 := by sorry
