-- Prove2me | Theorems.hex_a9.hex_38.Thm_GlobalTheory_CxForm_DensPow_altRows_apply
-- name    : GlobalTheory.CxForm.DensPow.altRows_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T19:19:23.876723+00:00
-- url     : https://prove2.me/theorems/a9382382-7077-5596-8b32-7f090fd1358a
-- title:
--   Dens Pow: alt Rows apply
-- statement:
--   The Dens Pow construction uses the alt Rows apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TopPowerHermitianFormDensity.lean#L58-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TopPowerHermitianFormDensity.lean#L58-L61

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

theorem GlobalTheory.CxForm.DensPow.altRows_apply (v : Fin n → Fin n → ℂ) : altRows n v = ∏ a, row a (v a) := by sorry
