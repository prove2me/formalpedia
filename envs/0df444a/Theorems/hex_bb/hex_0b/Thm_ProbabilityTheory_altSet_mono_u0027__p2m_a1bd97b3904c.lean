-- Prove2me | Theorems.hex_bb.hex_0b.Thm_ProbabilityTheory_altSet_mono_u0027__p2m_a1bd97b3904c
-- name    : ProbabilityTheory.altSet_mono_u0027__p2m_a1bd97b3904c
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:25:24.669969+00:00
-- url     : https://prove2.me/theorems/bb0b7500-23b7-4369-a09d-d8b32b67d44c
-- title:
--   Probability Theory: alt Set mono
-- statement:
--   The source theorem `ProbabilityTheory.altSet_mono'` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Quasimartingale/MaximalInequality.lean#L231-L233

import Definitions.hex_26.hex_06.Def_BrownianMotion_StochasticIntegral_Quasimartingale_MaximalInequality_F003_BM8fd8dc52

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rohit Manokaran, Rémy Degenne
-/

/-! # Maximal inequality for real quasimartingales -/


open MeasureTheory Finset Filter
open scoped ENNReal Topology MeasureTheory ProbabilityTheory.SimpleProcess

open ProbabilityTheory

variable {ι Ω : Type*} [LinearOrder ι]
  {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ} {μ : Measure Ω}
  {X : ι → Ω → ℝ} {τ σ : Ω → WithTop ι} {i : ι}

section Bridge

variable {F : Finset ι} {t : ι} {k l : ℕ}

end Bridge

/-! ### Upcrossing and alternation bounds along finite time sets -/



variable {a b : ℝ} {t : ι} {F : Finset ι} {m : ℕ}

theorem ProbabilityTheory.altSet_mono_u0027__p2m_a1bd97b3904c {a' b' : ℝ} (hab : a ≤ a') (hba : b' ≤ b) :
    altSet X F a b m ⊆ altSet X F a' b' m := by sorry
