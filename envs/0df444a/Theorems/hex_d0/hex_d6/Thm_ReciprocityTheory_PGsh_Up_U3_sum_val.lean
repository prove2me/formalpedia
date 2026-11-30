-- Prove2me | Theorems.hex_d0.hex_d6.Thm_ReciprocityTheory_PGsh_Up_U3_sum_val
-- name    : ReciprocityTheory.PGsh.Up.U3.sum_val
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T11:07:01.256652+00:00
-- url     : https://prove2.me/theorems/d0d6515e-5a0f-4f6f-87ad-442e29ffbc2f
-- title:
--   U3: sum val
-- statement:
--   The U3 construction uses the sum val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/VdetLeOfSpanLe.lean#L73-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/VdetLeOfSpanLe.lean#L73-L76

import Definitions.hex_32.hex_33.Def_ReciprocityTheory_DualLattices_ValuationDetEqOfSpanEq
import Definitions.hex_e0.hex_c0.Def_ReciprocityTheory_DualLattices_IsUnitDetOfSpanEq
import Definitions.hex_3f.hex_a8.Def_ReciprocityTheory_DualLattices_VIntCastLtOneOfDvd
import Definitions.hex_4a.hex_6e.Def_ReciprocityTheory_DualLattices_VdetLeOfSpanLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.PGsh ReciprocityTheory.PGsh.Up ReciprocityTheory.PGsh.Up.U3
open ReciprocityTheory.PGsh.L2
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C] {v : Valuation C NNReal}
variable {X : Type} [Fintype X] [DecidableEq X]
variable {p : ℕ} [hp : Fact p.Prime]

theorem ReciprocityTheory.PGsh.Up.U3.sum_val [NeZero p] : ∑ j : ZMod p, j.val = p * (p - 1) / 2 := by sorry
