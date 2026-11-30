-- Prove2me | Theorems.hex_7f.hex_bd.Thm_MeasureTheory_Submartingale_isRealQuasimartingale
-- name    : MeasureTheory.Submartingale.isRealQuasimartingale
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:51:01.518309+00:00
-- url     : https://prove2.me/theorems/7fbde917-7f5a-55bd-9497-1072bc08e27e
-- title:
--   Measure Theory Submartingale: is Real Quasimartingale
-- statement:
--   The source theorem `MeasureTheory.Submartingale.isRealQuasimartingale` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Quasimartingale/Basic.lean#L189-L193

import Definitions.hex_f1.hex_f7.Def_BrownianMotion_StochasticIntegral_Quasimartingale_Basic_F000_BM8fd8dc52

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-! # Real quasimartingales -/


open MeasureTheory
open scoped Function ProbabilityTheory.SimpleProcess

open ProbabilityTheory

variable {ι Ω : Type*} [LinearOrder ι] [OrderBot ι]
  {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ} {μ : Measure Ω}
  {X : ι → Ω → ℝ}

/-! ### Almost-sure regularity along countable time sets -/

-- todo: to be superceded by a more general `IsQuasimartingale`

/-! ### Martingales and submartingales are quasimartingales -/

theorem MeasureTheory.Submartingale.isRealQuasimartingale [SigmaFiniteFiltration μ 𝓕]
    (hX : Submartingale X 𝓕 μ) :
    IsRealQuasimartingale 𝓕 X μ := by sorry
