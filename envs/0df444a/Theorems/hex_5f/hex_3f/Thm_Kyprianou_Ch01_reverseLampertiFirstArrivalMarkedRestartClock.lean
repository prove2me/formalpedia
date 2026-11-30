-- Prove2me | Theorems.hex_5f.hex_3f.Thm_Kyprianou_Ch01_reverseLampertiFirstArrivalMarkedRestartClock
-- name    : Kyprianou.Ch01.reverseLampertiFirstArrivalMarkedRestartClock
-- status  : Open
-- author  : @pageman
-- created : 2026-11-23T17:52:32.116671+00:00
-- url     : https://prove2.me/theorems/5f3ffac7-c4a5-4e5d-a0c5-8a194ca23555
-- title:
--   Marked restart on the Poisson clock
-- statement:
--   Almost every first mark equals $j-1$ for a unique offspring index $j$. Freeze the restarted height at $y-1+j$ on that atom, and take the union over $j$. The mass of the union, on the event that the first arrival $A$ satisfies $A\le yt$, equals
--   $$\int_0^{yt}\lambda e^{-\lambda a}\sum_{j\ge 0}p_j\,K_{y-1+j}(t-a/y,k)\,da.$$
--
--   The density is the exponential law of $A$, and $K_{y-1+j}$ is the population law of the shifted driver.
-- source:
--   Kyprianou (2006), Section 1.3.4; marked first-event mixture of the nonexplosive inverse Lamperti law.

import Mathlib
import Definitions.hex_4a.hex_16.Def_Kyprianou_Ch01_BranchingClocks
import Definitions.hex_f3.hex_36.Def_Kyprianou_Ch01_LampertiInverse
import Definitions.hex_c8.hex_3e.Def_Kyprianou_Ch01_BranchingGenerator
import Definitions.hex_6a.hex_1c.Def_LeanLevy_Processes_CompoundPoisson
open MeasureTheory ProbabilityTheory Kyprianou.Ch01 Set Filter
open scoped NNReal ENNReal BigOperators Interval
set_option autoImplicit false

theorem Kyprianou.Ch01.reverseLampertiFirstArrivalMarkedRestartClock
    {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) [IsProbabilityMeasure Q]
    (rate : ℝ≥0) (hrate : 0 < rate)
    (offspring : PMF ℕ) (hNoZeroJumps : offspring 1 = 0)
    (arrival marks : ℕ → Ω → ℝ)
    (jumpLaw : Measure ℝ) [IsProbabilityMeasure jumpLaw]
    (hdriver : IsCompoundPoissonDriver arrival marks rate jumpLaw Q)
    (hSupport : jumpLaw
      {x : ℝ | ∃ k : ℕ, x = (k : ℝ) - 1} = 1)
    (hJumpMass : ∀ k : ℕ,
      jumpLaw ({((k : ℝ) - 1)} : Set ℝ) = offspring k)
    (hNoExplosion : ∀ y : ℕ, ∀ᵐ ω ∂Q,
      ∀ t : ℝ≥0, ∃ s : ℝ≥0,
        (t : ℝ≥0∞) <
          reciprocalOccupation (integerCompoundPoisson y arrival marks) s ω)
    (K : PopulationLaws)
    (hRealisation : ∀ (y : ℕ) (t : ℝ≥0) (k : ℕ),
      K y t k =
        Q {ω | (compoundPoissonToBranching
          (integerCompoundPoisson y arrival marks) t ω).toNat = k})
    (y : ℕ) (hy : 0 < y) (t : ℝ≥0) (ht : 0 < t) (k : ℕ) :
    (Q (⋃ j : ℕ, {ω |
          marks 0 ω = (j : ℝ) - 1 ∧
          (compoundPoissonToBranching
            (integerCompoundPoisson
              ((y - 1) + j)
              (fun n w => arrival (n + 1) w)
              (fun n w => marks (n + 1) w))
            (Real.toNNReal
              ((t : ℝ) -
                ProbabilityTheory.arrival arrival 0 ω / (y : ℝ)))
            ω).toNat = k ∧
          ¬ ((y : ℝ) * (t : ℝ) <
            ProbabilityTheory.arrival arrival 0 ω)})).toReal =
        ∫ a in (0 : ℝ)..(y : ℝ) * (t : ℝ),
          (rate : ℝ) * Real.exp (-((rate : ℝ) * a)) *
            ∑' j : ℕ, (offspring j).toReal *
              (K ((y - 1) + j)
                (Real.toNNReal ((t : ℝ) - a / (y : ℝ))) k).toReal := by
  sorry
