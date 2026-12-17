-- Prove2me | Theorems.hex_84.hex_aa.Thm_GlobalTheory_CxForm_bas_single_mul_bas
-- name    : GlobalTheory.CxForm.bas_single_mul_bas
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:40:20.84617+00:00
-- url     : https://prove2.me/theorems/84aaaca1-3770-58be-86d2-7d78a154e57c
-- title:
--   Cx Form: bas single mul bas
-- statement:
--   The Cx Form construction uses the bas single mul bas property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/BasSingleMulSelf.lean#L53-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/BasSingleMulSelf.lean#L53-L62

import Mathlib
import Definitions.hex_ba.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsTorusActionRot
import Definitions.hex_f7.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BasSingleMulSelf
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val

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
open MeasureTheory
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff
open GlobalTheory GlobalTheory.CxForm

theorem GlobalTheory.CxForm.bas_single_mul_bas {n : ℕ} (a : Fin (n + n)) (T : Finset (Fin (n + n))) :
    bas n {a} * bas n T ∈ holGe n (holCount T + if a.val < n then 1 else 0) := by sorry
