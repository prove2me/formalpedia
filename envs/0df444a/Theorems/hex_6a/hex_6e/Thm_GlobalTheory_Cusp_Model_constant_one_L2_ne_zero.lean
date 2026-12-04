-- Prove2me | Theorems.hex_6a.hex_6e.Thm_GlobalTheory_Cusp_Model_constant_one_L2_ne_zero
-- name    : GlobalTheory.Cusp.Model.constant_one_L2_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:26:31.163115+00:00
-- url     : https://prove2.me/theorems/6a6eb60c-e462-5cd9-9ed4-fd7643f2a53f
-- title:
--   Model: constant one L2 ne zero
-- statement:
--   The Model construction uses the constant one L2 ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ConstantOneNotCuspidalOfIsotropic.lean#L80-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ConstantOneNotCuspidalOfIsotropic.lean#L80-L84

import Mathlib
import Definitions.hex_32.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfBoundedContinuousInvariant
import Definitions.hex_aa.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstantOneNotCuspidalOfIsotropic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary
open scoped ENNReal Pointwise
open GlobalTheory GlobalTheory.Cusp GlobalTheory.Cusp.Model
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta GlobalTheory.Mem.Th CuspDecay.Model
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} (μ : Measure (GA D V)) [μ.IsHaarMeasure]

theorem GlobalTheory.Cusp.Model.constant_one_L2_ne_zero : constantOneDividedPowerChartLift V μ ≠ 0 := by sorry
