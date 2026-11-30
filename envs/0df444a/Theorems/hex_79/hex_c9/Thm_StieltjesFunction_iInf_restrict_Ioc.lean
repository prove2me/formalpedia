-- Prove2me | Theorems.hex_79.hex_c9.Thm_StieltjesFunction_iInf_restrict_Ioc
-- name    : StieltjesFunction.iInf_restrict_Ioc
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:17:49.904459+00:00
-- url     : https://prove2.me/theorems/79c9d979-8062-45a8-b5fb-2cd2a5df80df
-- title:
--   Stieltjes Function: i Inf restrict Ioc
-- statement:
--   The source theorem `StieltjesFunction.iInf_restrict_Ioc` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/MonotoneProcess.lean#L56-L66

import Definitions.hex_1f.hex_03.Def_BrownianMotion_StochasticIntegral_MonotoneProcess_F000

/-
Copyright (c) 2026 Yongxi Lin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yongxi Lin
-/

/-! # The Keneral Associated with a Process

-/


open MeasureTheory Filter Function Set Topology ProbabilityTheory
open scoped ENNReal

variable {ι Ω E : Type*} [TopologicalSpace ι] [LinearOrder ι] {a b : ι}
variable {mΩ : MeasurableSpace Ω} {ℱ : Filtration ι mΩ}
variable {X : ι → Ω → ℝ} {Y : ι → Ω → E}



variable [OrderTopology ι] [DenselyOrdered ι]

theorem StieltjesFunction.iInf_restrict_Ioc (f : StieltjesFunction ι) (hab : a < b) :
    ⨅ i, (f.restrict (Ioc a b)) i = f a := by sorry
