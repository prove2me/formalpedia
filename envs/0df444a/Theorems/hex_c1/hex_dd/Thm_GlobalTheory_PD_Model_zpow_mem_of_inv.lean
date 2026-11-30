-- Prove2me | Theorems.hex_c1.hex_dd.Thm_GlobalTheory_PD_Model_zpow_mem_of_inv
-- name    : GlobalTheory.PD.Model.zpow_mem_of_inv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:50:13.200015+00:00
-- url     : https://prove2.me/theorems/c1dd9ffa-8437-5610-b52d-b1b535d662ec
-- title:
--   Model: zpow mem of inv
-- statement:
--   The Model construction uses the zpow mem of inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsFracOfAdjoinEqTop.lean#L62-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsFracOfAdjoinEqTop.lean#L62-L67

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_5a.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFracOfAdjoinEqTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PD GlobalTheory.PD.Model
open GlobalTheory.PD
variable (k : Type) [Field k] (d : ℕ)
variable (k : Type) [Field k] {F : Type} [Field F] [Algebra k F] {d : ℕ} (x : Fin (d + 1) → F)

theorem GlobalTheory.PD.Model.zpow_mem_of_inv {S : Subalgebra k F} {a : F} (ha : a ∈ S) (ha' : a⁻¹ ∈ S) (m : ℤ) : a ^ m ∈ S := by sorry
