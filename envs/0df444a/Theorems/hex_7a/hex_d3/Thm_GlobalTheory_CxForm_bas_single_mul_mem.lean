-- Prove2me | Theorems.hex_7a.hex_d3.Thm_GlobalTheory_CxForm_bas_single_mul_mem
-- name    : GlobalTheory.CxForm.bas_single_mul_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:31:25.719222+00:00
-- url     : https://prove2.me/theorems/7ad3ebc1-bd93-562a-a0d8-994d60599ca1
-- title:
--   Cx Form: bas single mul mem
-- statement:
--   The Cx Form construction uses the bas single mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/BasSingleMulSelf.lean#L64-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/BasSingleMulSelf.lean#L64-L76

import Mathlib
import Definitions.hex_ba.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsTorusActionRot
import Definitions.hex_f7.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BasSingleMulSelf
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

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

theorem GlobalTheory.CxForm.bas_single_mul_mem {n : ℕ} (a : Fin (n + n)) {q : ℕ} {y : Alt n} (hy : y ∈ holGe n q) :
    bas n {a} * y ∈ holGe n (q + if a.val < n then 1 else 0) := by sorry
