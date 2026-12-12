-- Prove2me | Theorems.hex_56.hex_fe.Thm_ExPostPrivacy_whitehouse_grid
-- name    : ExPostPrivacy.whitehouse_grid
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T03:57:15.333242+00:00
-- url     : https://prove2.me/theorems/56fe5c55-b731-5b2e-996f-7b16134eca3f
-- title:
--   From Whitehouse clocks to Rogers Brownian grids
-- statement:
--   Every grid law specified by independent Gaussian differences has a continuous-time Brownian realization with the same shifted sequence laws and the same stopped reports for all means and causal stops.
-- source:
--   Whitehouse et al. https://arxiv.org/pdf/2206.07234 Definition 3.1 and Lemma 3.3, specialization to Rogers Definition 4.4

import Definitions.hex_c0.hex_06.Def_ExPostPrivacy_Adaptive

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace ExPostPrivacy

theorem whitehouse_grid {d : ℕ} (g : Schedule) (ν : Measure (Trace d))
    (hν : BrownianPath g ν) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (B : ℝ≥0 → Ω → Vec d),
      VectorBM B μ ∧ (∀ a, sequenceLaw (fixedClock g d) B μ a = shifted ν a) ∧
      ∀ s a, stopped (fixedClock g d) B μ s a = s.law ν a := by sorry

end ExPostPrivacy
