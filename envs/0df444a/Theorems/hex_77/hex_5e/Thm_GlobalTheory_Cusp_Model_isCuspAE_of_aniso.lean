-- Prove2me | Theorems.hex_77.hex_5e.Thm_GlobalTheory_Cusp_Model_isCuspAE_of_aniso
-- name    : GlobalTheory.Cusp.Model.isCuspAE_of_aniso
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:25:51.490957+00:00
-- url     : https://prove2.me/theorems/775e151e-1779-5875-8645-1027d34c389f
-- title:
--   Model: is Cusp AE of aniso
-- statement:
--   The Model construction uses the is Cusp AE of aniso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ConstantOneNotCuspidalOfIsotropic.lean#L138-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ConstantOneNotCuspidalOfIsotropic.lean#L138-L139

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
omit [μ.IsHaarMeasure]

theorem GlobalTheory.Cusp.Model.isCuspAE_of_aniso (h : wittIndex V = 0) (F : DividedPowerChartLift V μ) : IsCuspAE V μ F := by sorry
