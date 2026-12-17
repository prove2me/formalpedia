-- Prove2me | Theorems.hex_79.hex_d8.Thm_GlobalTheory_LocFub_headLastMeas_measurePreserving
-- name    : GlobalTheory.LocFub.headLastMeas_measurePreserving
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:39:30.361393+00:00
-- url     : https://prove2.me/theorems/79d8865c-84f4-5210-bc37-d0069de68e0d
-- title:
--   Loc Fub: head Last Meas measure Preserving
-- statement:
--   The Loc Fub construction uses the head Last Meas measure Preserving property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeadLastMeasMeasurePreserving.lean#L42-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeadLastMeasMeasurePreserving.lean#L42-L47

import Mathlib
import Definitions.hex_a4.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeadLApply
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_3d.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeadLastMeasMeasurePreserving
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set MeasureTheory
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.CxForm GlobalTheory.LocFub
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LocFub

theorem GlobalTheory.LocFub.headLastMeas_measurePreserving (n : ℕ) : MeasurePreserving (headLastMeas n) := by sorry
