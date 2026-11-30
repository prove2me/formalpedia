-- Prove2me | Theorems.hex_6d.hex_7b.Thm_ProbabilityTheory_LocalMono
-- name    : ProbabilityTheory.LocalMono
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:19:08.21268+00:00
-- url     : https://prove2.me/theorems/6d7bb965-b60c-5943-a58c-592acbdca543
-- title:
--   Probability Theory: Local Mono
-- statement:
--   The source theorem `ProbabilityTheory.LocalMono` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/LocalMonad.lean#L35-L38

import Definitions.hex_f0.hex_e1.Def_BrownianMotion_StochasticIntegral_LocalMonad_F000

/-
Copyright (c) 2025 Kexing Ying. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kexing Ying
-/

/-! # The Local Monad on Stable Properties

-/


open MeasureTheory Filter CategoryTheory Filtration
open scoped ENNReal Topology

open ProbabilityTheory

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [Zero E]
  [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  {𝓕 : Filtration ι mΩ}

theorem ProbabilityTheory.LocalMono (P : Measure Ω) {p q : StableCat E 𝓕} (h : p ⟶ q) (u : ι → Ω → E) :
    (Local P p).1 u ≤ (Local P q).1 u := by sorry
