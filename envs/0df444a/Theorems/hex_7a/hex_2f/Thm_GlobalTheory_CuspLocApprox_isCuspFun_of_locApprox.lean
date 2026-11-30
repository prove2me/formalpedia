-- Prove2me | Theorems.hex_7a.hex_2f.Thm_GlobalTheory_CuspLocApprox_isCuspFun_of_locApprox
-- name    : GlobalTheory.CuspLocApprox.isCuspFun_of_locApprox
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:38:21.319173+00:00
-- url     : https://prove2.me/theorems/7a2f586e-d11e-5afc-97d8-50e09def8ba2
-- title:
--   Cusp Loc Approx: is Cusp Fun of loc Approx
-- statement:
--   The Cusp Loc Approx construction uses the is Cusp Fun of loc Approx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegralEqZeroOfForallApprox.lean#L48-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegralEqZeroOfForallApprox.lean#L48-L82

import Mathlib
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_a4.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralEqZeroOfForallApprox
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta MeasureTheory NumberField
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CuspLocApprox
variable {D : D7} {V : HSp D}

theorem GlobalTheory.CuspLocApprox.isCuspFun_of_locApprox {f : GA D V → ℂ} (h : LocApprox V f) : IsCuspFun V f := by sorry
