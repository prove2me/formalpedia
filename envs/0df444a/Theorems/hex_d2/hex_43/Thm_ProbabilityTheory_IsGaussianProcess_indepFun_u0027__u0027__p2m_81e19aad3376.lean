-- Prove2me | Theorems.hex_d2.hex_43.Thm_ProbabilityTheory_IsGaussianProcess_indepFun_u0027__u0027__p2m_81e19aad3376
-- name    : ProbabilityTheory.IsGaussianProcess.indepFun_u0027__u0027__p2m_81e19aad3376
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:17:02.578482+00:00
-- url     : https://prove2.me/theorems/d243968a-4fc4-5c3c-98e0-45fcb0565f6d
-- title:
--   Jointly Gaussian processes with zero cross-covariance are independent
-- statement:
--   Let $X=(X_s)_{s\in S}$ and $Y=(Y_t)_{t\in T}$ be real-valued processes on a common measured space. Assume the combined process indexed by the disjoint union of $S$ and $T$ is Gaussian, every coordinate of both processes is measurable, and $$\operatorname{Cov}_P(X_s,Y_t)=0\quad(s\in S,\ t\in T).$$ Then the two path-valued random functions are independent under $P$.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/GaussianProcess.lean#L28-L34

import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

/-
Copyright (c) 2025 Etienne Marion. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Etienne Marion
-/

/-!
# Gaussian processes

-/


open MeasureTheory InnerProductSpace Finset
open scoped ENNReal NNReal RealInnerProductSpace

open ProbabilityTheory

variable {S T Ω E F : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X Y : T → Ω → E}

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

variable [SecondCountableTopology E]

theorem ProbabilityTheory.IsGaussianProcess.indepFun_u0027__u0027__p2m_81e19aad3376 {X : S → Ω → ℝ} {Y : T → Ω → ℝ}
    (h : IsGaussianProcess (Sum.elim X Y) P) (hX : ∀ s, Measurable (X s))
    (hY : ∀ t, Measurable (Y t)) (h' : ∀ s t, cov[X s, Y t; P] = 0) :
    IndepFun (fun ω s ↦ X s ω) (fun ω t ↦ Y t ω) P := by sorry
