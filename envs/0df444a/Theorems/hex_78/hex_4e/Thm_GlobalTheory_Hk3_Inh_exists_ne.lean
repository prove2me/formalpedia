-- Prove2me | Theorems.hex_78.hex_4e.Thm_GlobalTheory_Hk3_Inh_exists_ne
-- name    : GlobalTheory.Hk3.Inh.exists_ne
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:57:47.961009+00:00
-- url     : https://prove2.me/theorems/784eda00-1842-5e21-9161-83c3b8f3251d
-- title:
--   Inh: exists ne
-- statement:
--   The Inh construction uses the exists ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MulSelfEqOneIffOfLinearOrderedCommGroupWithZero.lean#L179-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MulSelfEqOneIffOfLinearOrderedCommGroupWithZero.lean#L179-L188

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_c5.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MulSelfEqOneIffOfLinearOrderedCommGroupWithZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.UG Matrix
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.Inh
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]

theorem GlobalTheory.Hk3.Inh.exists_ne : ∃ a : K9, a ^ 3 ≠ a := by sorry
