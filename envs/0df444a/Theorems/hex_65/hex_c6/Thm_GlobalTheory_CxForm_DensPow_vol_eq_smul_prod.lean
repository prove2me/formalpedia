-- Prove2me | Theorems.hex_65.hex_c6.Thm_GlobalTheory_CxForm_DensPow_vol_eq_smul_prod
-- name    : GlobalTheory.CxForm.DensPow.vol_eq_smul_prod
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T19:18:47.224942+00:00
-- url     : https://prove2.me/theorems/65c64f1d-9ceb-510b-a953-a8bfe6df0333
-- title:
--   Dens Pow: vol eq smul prod
-- statement:
--   The Dens Pow construction uses the vol eq smul prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TopPowerHermitianFormDensity.lean#L110-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TopPowerHermitianFormDensity.lean#L110-L112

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

theorem GlobalTheory.CxForm.DensPow.vol_eq_smul_prod (n : ℕ) : vol n = (Complex.I / 2) ^ n • ∏ a, sym (a, a) := by sorry
