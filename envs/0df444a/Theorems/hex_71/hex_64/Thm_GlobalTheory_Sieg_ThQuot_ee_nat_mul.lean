-- Prove2me | Theorems.hex_71.hex_64.Thm_GlobalTheory_Sieg_ThQuot_ee_nat_mul
-- name    : GlobalTheory.Sieg.ThQuot.ee_nat_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:24:39.344342+00:00
-- url     : https://prove2.me/theorems/7164f2f6-9bda-4b52-b468-263fec19322f
-- title:
--   Th Quot: ee nat mul
-- statement:
--   The Th Quot construction uses the ee nat mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SmoothedThetaQProductEqOddThetaProductQuotient.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SmoothedThetaQProductEqOddThetaProductQuotient.lean#L14-L16

import Mathlib
import Definitions.hex_bd.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Imports
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_aa.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedThetaQProductEqOddThetaProductQuotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Manifold
open GlobalTheory.Sieg GlobalTheory.QFam
open GlobalTheory GlobalTheory.Sieg GlobalTheory.Sieg.ThQuot

theorem GlobalTheory.Sieg.ThQuot.ee_nat_mul (n : ℕ) (z : ℂ) : ee ((n : ℂ) * z) = ee z ^ n := by sorry
