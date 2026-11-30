-- Prove2me | Theorems.hex_ce.hex_9f.Thm_exists_martingalPart_lim
-- name    : exists_martingalPart_lim
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:36:34.150574+00:00
-- url     : https://prove2.me/theorems/ce9f7eb1-fb40-4b94-b0d4-2df15d6630c0
-- title:
--   exists martingal Part lim
-- statement:
--   The source theorem `exists_martingalPart_lim` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/DoobMeyer.lean#L1429-L1456

import Definitions.hex_86.hex_b9.Def_BrownianMotion_StochasticIntegral_ClassD_F003
import Definitions.hex_9c.hex_81.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F012

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-! # Doob-Meyer decomposition theorem

-/


open MeasureTheory Filter Order ProbabilityTheory Convexity
open scoped NNReal ENNReal Topology

section DenseMesh

end DenseMesh

section Estimate

section equation5

end equation5

end Estimate

section UniformIntegrability

end UniformIntegrability

-- We define the step extensions of the discrete martingale and predictable parts.
section StepProcesses

end StepProcesses

-- Convergence of convex combinations of the step processes, for generic weights.
section WeightsSumConv

variable {ι Ω : Type*} [TopologicalSpace ι] [SecondCountableTopology ι] [LinearOrder ι]
  [OrderBot ι] [OrderTop ι] [OrderTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {S : ι → Ω → ℝ} {𝓕 : Filtration ι mΩ} {a : ℕ → StdSimplex ℝ ℕ} {M : Ω → ℝ}

variable [IsFiniteMeasure P]

end WeightsSumConv

-- We define the martingale part in the Doob-Meyer decomposition: the càdlàg modification of the
-- martingale of conditional expectations of the `L¹` limit `martingaleLim`.

theorem exists_martingalPart_lim {ι Ω : Type*} [TopologicalSpace ι]
    [SecondCountableTopology ι] [MeasurableSpace ι] [LinearOrder ι] [OrderBot ι] [OrderTop ι]
    [OrderTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {S : ι → Ω → ℝ}
    {𝓕 : Filtration ι mΩ} (hd : ClassD S 𝓕 P) (hs : Submartingale S 𝓕 P) :
    ∃ M : Ω → ℝ, ∃ a : ℕ → StdSimplex ℝ ℕ, Integrable M P ∧
      (∀ n, ∀ m < n, (a n).weights m = 0) ∧
      Tendsto (fun n ↦ eLpNorm ((a n).weights.sum (fun m r ↦ r • martingaleSeqTop S 𝓕 P m) - M) 1 P)
        atTop (𝓝 0) ∧
      ∀ᵐ ω ∂P, ∀ t ∈ denseSet ι, Tendsto (fun n ↦ ((a n).weights.sum
        fun m r ↦ r • predictableSeqStep P S 𝓕 m) t ω) atTop (𝓝 (S t ω - P[M | 𝓕 t] ω)) := by sorry
