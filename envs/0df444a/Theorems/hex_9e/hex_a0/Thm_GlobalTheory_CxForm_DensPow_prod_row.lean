-- Prove2me | Theorems.hex_9e.hex_a0.Thm_GlobalTheory_CxForm_DensPow_prod_row
-- name    : GlobalTheory.CxForm.DensPow.prod_row
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T19:18:47.637346+00:00
-- url     : https://prove2.me/theorems/9ea07a8e-50b7-583f-bc6e-7345455a93a6
-- title:
--   Dens Pow: prod row
-- statement:
--   The Dens Pow construction uses the prod row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TopPowerHermitianFormDensity.lean#L77-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TopPowerHermitianFormDensity.lean#L77-L82

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_c1.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopPowerHermitianFormDensity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CxForm
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CxForm GlobalTheory.CxForm.DensPow
variable {n : ℕ}

theorem GlobalTheory.CxForm.DensPow.prod_row (H : Matrix (Fin n) (Fin n) ℂ) : ∏ a, row a (H a) = H.det • ∏ a, sym (a, a) := by sorry
