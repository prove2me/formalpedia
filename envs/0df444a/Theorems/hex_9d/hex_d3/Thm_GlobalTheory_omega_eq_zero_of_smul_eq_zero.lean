-- Prove2me | Theorems.hex_9d.hex_d3.Thm_GlobalTheory_omega_eq_zero_of_smul_eq_zero
-- name    : GlobalTheory.omega_eq_zero_of_smul_eq_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:39:32.732957+00:00
-- url     : https://prove2.me/theorems/9dd30066-b347-57f0-a179-0d1bfedbf34f
-- title:
--   Global Theory: omega eq zero of smul eq zero
-- statement:
--   The Global Theory construction uses the omega eq zero of smul eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PDivisibleDifferentialsTorsionFree.lean#L13-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PDivisibleDifferentialsTorsionFree.lean#L13-L27

import Mathlib
import Definitions.hex_57.hex_10.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__InjectiveOfSmulMemRange_2dd4f395430d1cd0
import Definitions.hex_0c.hex_90.Def_ReciprocityTheory_DualLattices_ExistsPrimitiveRoot
import Definitions.hex_40.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivisibleDifferentialsTorsionFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ideal CategoryTheory Opposite
open GlobalTheory
open PDivGroup Sandwich Dieudonne

theorem GlobalTheory.omega_eq_zero_of_smul_eq_zero : GlobalTheory.Published.PrismaticDieudonneHodge → ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C], v.Integers O → ∀ [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] (G : GlobalTheory.PDivGroup p O) (c : O) (w : G.omega), c ≠ 0 → c • w = 0 → w = 0 := by sorry
