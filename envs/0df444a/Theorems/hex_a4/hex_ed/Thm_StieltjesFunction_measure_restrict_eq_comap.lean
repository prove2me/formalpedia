-- Prove2me | Theorems.hex_a4.hex_ed.Thm_StieltjesFunction_measure_restrict_eq_comap
-- name    : StieltjesFunction.measure_restrict_eq_comap
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:18:13.98908+00:00
-- url     : https://prove2.me/theorems/a4edd5dc-633e-499e-b80a-b075b27d2b9a
-- title:
--   Stieltjes Function: measure restrict eq comap
-- statement:
--   The source theorem `StieltjesFunction.measure_restrict_eq_comap` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/MonotoneProcess.lean#L125-L135

import Definitions.hex_54.hex_c1.Def_BrownianMotion_StochasticIntegral_MonotoneProcess_F002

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

variable [MeasurableSpace ι] [BorelSpace ι] [CompactIccSpace ι] [SecondCountableTopology ι]

theorem StieltjesFunction.measure_restrict_eq_comap (f : StieltjesFunction ι) (a b : ι) :
    (f.restrict (Ioc a b)).measure = f.measure.comap Subtype.val := by sorry
