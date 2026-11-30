-- Prove2me | Theorems.hex_d9.hex_bc.Thm_GlobalTheory_PhiGam_Model_isEmpty_ringPG_zero
-- name    : GlobalTheory.PhiGam.Model.isEmpty_ringPG_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:07:49.160967+00:00
-- url     : https://prove2.me/theorems/d9bc32f5-1502-4c7e-944a-8bcfcff1efe6
-- title:
--   Model: is Empty ring PG zero
-- statement:
--   The Model construction uses the is Empty ring PG zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LatticeMembershipByPowerSeries.lean#L387-L406
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LatticeMembershipByPowerSeries.lean#L387-L406

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_5a.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LatticeMembershipByPowerSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PhiGam GlobalTheory.PhiGam.Model
open scoped LaurentSeries PowerSeries
open GlobalTheory.PhiGam
variable {k : Type} [Field k]

theorem GlobalTheory.PhiGam.Model.isEmpty_ringPG_zero : IsEmpty (RingPG k 0) := by sorry
