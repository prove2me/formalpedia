-- Prove2me | Theorems.hex_97.hex_d5.Thm_Kyprianou_Ch06_Bridges_bivariateProjectionSubordinator
-- name    : Kyprianou.Ch06.Bridges.bivariateProjectionSubordinator
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T12:03:39.775959+00:00
-- url     : https://prove2.me/theorems/97d5efa9-76bb-467e-af42-67e4c8ae112e
-- title:
--   bivariateProjectionSubordinator
-- statement:
--   Monotone continuous scalar projections preserving ordered differences inherit the scalar subordinator laws from joint bivariate increments.
-- source:
--   Kyprianou (2006), Chapter 6, cross-chapter interface

import Definitions.hex_c3.hex_a8.Def_Kyprianou_Ch06_BivariateSubordinator
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.bivariateProjectionSubordinator {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (S : NNReal → Ω → NNReal × NNReal)
    (h : Kyprianou.Ch06.IsBivariateSubordinator P S)
    (p : NNReal × NNReal → ℝ) (hp : Continuous p) (hm : Monotone p)
    (hz : p (0,0) = 0)
    (hd : ∀ a b : NNReal × NNReal, b ≤ a → p (a-b) = p a-p b) :
    Kyprianou.Ch06.IsSubordinatorProcess P (fun t w => p (S t w))  := by
  sorry
