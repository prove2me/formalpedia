-- Prove2me | Theorems.hex_b2.hex_ef.Thm_GlobalTheory_IndefiniteRowSideFullHecke_MultiplicationKernelIdentity_mem_addValuationIntegerRing_iff
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.MultiplicationKernelIdentity.mem_addValuationIntegerRing_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:37:23.376128+00:00
-- url     : https://prove2.me/theorems/b2ef04c4-4600-4c81-b0e4-1a8c4f5a56b0
-- title:
--   Multiplication Kernel Identity: mem add Valuation Integer Ring iff
-- statement:
--   The Multiplication Kernel Identity construction uses the mem add Valuation Integer Ring iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/MultiplicationKernelIdentity.lean#L14-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/MultiplicationKernelIdentity.lean#L14-L14

import Mathlib
import Definitions.hex_7d.hex_fa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_MultiplicationKernelIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Module
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.MultiplicationKernelIdentity
variable {C : Type} [Field C]

theorem GlobalTheory.IndefiniteRowSideFullHecke.MultiplicationKernelIdentity.mem_addValuationIntegerRing_iff (v : AddValuation C (WithTop ℝ)) (x : C) : x ∈ Int0 v ↔ 0 ≤ v x := by sorry
