-- Prove2me | Theorems.hex_58.hex_44.Thm_GlobalTheory_StableRange_local_exists_isUnit_det
-- name    : GlobalTheory.StableRange.local_exists_isUnit_det
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T17:19:42.95755+00:00
-- url     : https://prove2.me/theorems/58446c4b-3115-5102-8143-5ef10b376f8b
-- title:
--   Stable Range: local exists is Unit det
-- statement:
--   The Stable Range construction uses the local exists is Unit det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralUnimodularCompletion.lean#L76-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralUnimodularCompletion.lean#L76-L86

import Mathlib
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_cc.hex_15.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ScaledIntegerPeriodic
import Definitions.hex_83.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulRightMemSB
import Definitions.hex_9f.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralUnimodularCompletion
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.KSplit GlobalTheory.GJReg
open Classical
noncomputable section
open GlobalTheory GlobalTheory.StableRange
open LinearMap Module

theorem GlobalTheory.StableRange.local_exists_isUnit_det {R n : Type} [CommRing R] [IsLocalRing R] [Fintype n] [DecidableEq n]
    (A S C D : Matrix n n R) (h : C * A + D * S = 1) : ∃ T : Matrix n n R, IsUnit (A + T * S).det := by sorry
