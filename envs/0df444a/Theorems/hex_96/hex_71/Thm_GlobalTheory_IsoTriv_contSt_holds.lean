-- Prove2me | Theorems.hex_96.hex_71.Thm_GlobalTheory_IsoTriv_contSt_holds
-- name    : GlobalTheory.IsoTriv.contSt_holds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:25:24.04215+00:00
-- url     : https://prove2.me/theorems/9671734e-3594-572e-af2c-f08d7f597eea
-- title:
--   Iso Triv: cont St holds
-- statement:
--   The Iso Triv construction uses the cont St holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeriesCoeffUniformlyContinuousInCoeffsProof.lean#L98-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeriesCoeffUniformlyContinuousInCoeffsProof.lean#L98-L109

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
open GlobalTheory GlobalTheory.IsoTriv
open MvPowerSeries

theorem GlobalTheory.IsoTriv.contSt_holds : ContSt := by sorry
