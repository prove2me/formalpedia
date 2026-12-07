-- Prove2me | Theorems.hex_d8.hex_9c.Thm_GlobalTheory_CxForm_LocStokes_dens_delAt
-- name    : GlobalTheory.CxForm.LocStokes.dens_delAt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T19:23:09.999896+00:00
-- url     : https://prove2.me/theorems/d89c595a-ec9f-5626-9cec-26f0eb9ba666
-- title:
--   Loc Stokes: dens del At
-- statement:
--   The Loc Stokes construction uses the dens del At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralDelFnMulEqZeroOfIsForm.lean#L45-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralDelFnMulEqZeroOfIsForm.lean#L45-L49

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_f8.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopDegreeDensityPullbackEqNormSqDetMul
import Definitions.hex_f9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFormMul
import Definitions.hex_7c.hex_9e.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_IntegralFderivApplyEqZero
import Definitions.hex_8f.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralDelFnMulEqZeroOfIsForm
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
open Set Filter Topology Matrix MeasureTheory
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.GoodMetric (coordVec)
open scoped ContDiff ComplexOrder
open GlobalTheory GlobalTheory.CxForm GlobalTheory.CxForm.LocStokes
open GlobalTheory.CxForm
variable {n : ℕ}

theorem GlobalTheory.CxForm.LocStokes.dens_delAt (F : V n → Alt n) (v : V n) : dens (delAt F v) =
    ∑ a, ∑ S, GlobalTheory.del (fun x => (bas n).repr (F x) S) v (coordVec a) *
      ((bas n).repr (dz a * bas n S) Finset.univ / (bas n).repr (vol n : Alt n) Finset.univ) := by sorry
