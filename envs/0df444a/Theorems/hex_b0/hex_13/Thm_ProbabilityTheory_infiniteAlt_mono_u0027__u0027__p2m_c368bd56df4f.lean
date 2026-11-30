-- Prove2me | Theorems.hex_b0.hex_13.Thm_ProbabilityTheory_infiniteAlt_mono_u0027__u0027__p2m_c368bd56df4f
-- name    : ProbabilityTheory.infiniteAlt_mono_u0027__u0027__p2m_c368bd56df4f
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:35:41.573051+00:00
-- url     : https://prove2.me/theorems/b0138455-419d-403b-8ea3-046e84c61106
-- title:
--   Probability Theory: infinite Alt mono
-- statement:
--   The source theorem `ProbabilityTheory.infiniteAlt_mono''` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Quasimartingale/MaximalInequality.lean#L296-L305

import Definitions.hex_ab.hex_22.Def_BrownianMotion_StochasticIntegral_Quasimartingale_MaximalInequality_F004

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

theorem ProbabilityTheory.infiniteAlt_mono_u0027__u0027__p2m_c368bd56df4f {T : Set ι} {s t : ι} (h : s ≤ t) :
    infiniteAlt T s X a b ⊆ infiniteAlt T t X a b := by sorry
