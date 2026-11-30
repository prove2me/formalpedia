-- Prove2me | Theorems.hex_5d.hex_20.Thm_MeasureTheory_Submartingale_monotone_convex_comp
-- name    : MeasureTheory.Submartingale.monotone_convex_comp
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:51:00.797104+00:00
-- url     : https://prove2.me/theorems/5d20ba1c-f85f-5854-a039-70360b81401e
-- title:
--   Measure Theory Submartingale: monotone convex comp
-- statement:
--   The source theorem `MeasureTheory.Submartingale.monotone_convex_comp` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Martingale.lean#L91-L101

import Definitions.hex_8d.hex_6a.Def_BrownianMotion_Auxiliary_Filtration_F000_BM8fd8dc52
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.Probability.Martingale.Basic

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Thomas Zhu
-/

/-!
# Properties of martingales and submartingales

This file contains auxiliary results about martingales and submartingales that are not yet in
Mathlib.

## Main statements

* `Martingale.indicator`: the product of a martingale with the indicator of a set that is
  measurable with respect to the first σ-algebra of the filtration is a martingale.
* `Martingale.indexComap`, `Submartingale.indexComap`: reindexing a (sub)martingale along a monotone
  map gives a (sub)martingale with respect to the filtration `Filtration.indexComap`.
* `Martingale.submartingale_convex_comp`: the composition of a martingale with a continuous convex
  function is a submartingale.
* `Martingale.submartingale_norm`: the norm of a martingale is a submartingale.
* `Submartingale.monotone_convex_comp`: the composition of a submartingale with a monotone
  continuous convex function is a submartingale.
-/


open MeasureTheory

variable {ι Ω E : Type*} [Preorder ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ι → Ω → E} {𝓕 : Filtration ι mΩ}

section Basic

end Basic

section IndexComap

variable {ι' : Type*} [Preorder ι'] {f : ι' → ι}

end IndexComap



variable [CompleteSpace E] [SigmaFiniteFiltration P 𝓕] {φ : E → ℝ}

theorem MeasureTheory.Submartingale.monotone_convex_comp [Preorder E] (hX : Submartingale X 𝓕 P)
    (hφ_mono : Monotone φ) (hφ_cvx : ConvexOn ℝ Set.univ φ) (hφ_cont : Continuous φ)
    (hφ_int : ∀ t, Integrable (fun ω ↦ φ (X t ω)) P) :
    Submartingale (fun t ω ↦ φ (X t ω)) 𝓕 P := by sorry
