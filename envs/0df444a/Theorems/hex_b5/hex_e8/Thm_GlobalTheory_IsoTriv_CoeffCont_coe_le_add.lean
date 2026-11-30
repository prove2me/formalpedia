-- Prove2me | Theorems.hex_b5.hex_e8.Thm_GlobalTheory_IsoTriv_CoeffCont_coe_le_add
-- name    : GlobalTheory.IsoTriv.CoeffCont.coe_le_add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:25:34.366866+00:00
-- url     : https://prove2.me/theorems/b5e878d6-8b26-50e0-9540-1009fb237f56
-- title:
--   Coeff Cont: coe le add
-- statement:
--   The Coeff Cont construction uses the coe le add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeriesCoeffUniformlyContinuousInCoeffsProof.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeriesCoeffUniformlyContinuousInCoeffsProof.lean#L12-L14

import Mathlib
import Definitions.hex_18.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvIsIntMapMap
import Definitions.hex_5a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeriesCoeffUniformlyContinuousInCoeffsProof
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
open GlobalTheory GlobalTheory.IsoTriv GlobalTheory.IsoTriv.CoeffCont
open MvPowerSeries

theorem GlobalTheory.IsoTriv.CoeffCont.coe_le_add {a b : WithTop ℝ} {x y : ℝ} (ha : (x : WithTop ℝ) ≤ a) (hb : (y : WithTop ℝ) ≤ b) :
    ((x + y : ℝ) : WithTop ℝ) ≤ a + b := by sorry
