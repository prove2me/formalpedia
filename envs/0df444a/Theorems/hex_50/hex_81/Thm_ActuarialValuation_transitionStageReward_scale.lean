-- Prove2me | Theorems.hex_50.hex_81.Thm_ActuarialValuation_transitionStageReward_scale
-- name    : ActuarialValuation.transitionStageReward_scale
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-08T23:13:56.627868+00:00
-- url     : https://prove2.me/theorems/5081b039-e889-4503-97c1-6787b69edfab
-- title:
--   Transition-benefit stage valuation is homogeneous
-- statement:
--   Scaling all transition benefits scales the expected payment.
--
--   **Mathematical statement**
--
--   $$
--   R^{\rm tr}(ab)=aR^{\rm tr}(b)
--   $$
-- source:
--   Promislow, Fundamentals of Actuarial Mathematics, third edition (2015), Chapter 19 §19.2.2 equations (19.2)-(19.4) and §19.2.3 equation (19.6); Dickson, Hardy and Waters (2009), Actuarial Mathematics for Life Contingent Risks, Chapter 8 §§8.3-8.7, https://doi.org/10.1017/CBO9780511800146.009; Norris, Markov Chains (1997), Chapter 1 §1.1

import Mathlib
import Definitions.hex_9b.hex_27.Def_actuarial_transitionStageReward
open MeasureTheory

namespace ActuarialValuation

theorem transitionStageReward_scale {S : Type*} [Fintype S] (μ : S → ℝ) (P : S → S → ℝ) (b : S → S → ℝ) (a : ℝ)
  :
  transitionStageReward μ P (fun i j => a * b i j) = a * transitionStageReward μ P b := by sorry

end ActuarialValuation
