-- Prove2me | Theorems.hex_c6.hex_86.Thm_GlobalTheory_Hk3_IntWitt_isUnit_valuationSubring_iff
-- name    : GlobalTheory.Hk3.IntWitt.isUnit_valuationSubring_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:31:09.449505+00:00
-- url     : https://prove2.me/theorems/c686675b-27e6-517b-9022-06d1512a6053
-- title:
--   Int Witt: is Unit valuation Subring iff
-- statement:
--   The Int Witt construction uses the is Unit valuation Subring iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIntegralDualOfIndependentModUniformizer.lean#L20-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIntegralDualOfIndependentModUniformizer.lean#L20-L41

import Mathlib
import Definitions.hex_bb.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DvdPowZeroIff
import Definitions.hex_7e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntegralDualOfIndependentModUniformizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.IntWitt
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]

theorem GlobalTheory.Hk3.IntWitt.isUnit_valuationSubring_iff (x : (Valued.v : Valuation L (WithZero (Multiplicative ℤ))).valuationSubring) :
    IsUnit x ↔ Valued.v (x : L) = 1 := by sorry
