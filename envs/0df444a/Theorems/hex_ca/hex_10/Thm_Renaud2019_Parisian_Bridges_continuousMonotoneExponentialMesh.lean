-- Prove2me | Theorems.hex_ca.hex_10.Thm_Renaud2019_Parisian_Bridges_continuousMonotoneExponentialMesh
-- name    : Renaud2019.Parisian.Bridges.continuousMonotoneExponentialMesh
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:48:19.493486+00:00
-- url     : https://prove2.me/theorems/ca107399-3506-59b1-b5bb-26c9d1918f13
-- title:
--   Squared exponential mesh variations vanish for continuous monotone paths
-- statement:
--   The relative exponential increments are dominated by the additive exponential increments. Uniform continuity on the compact time interval makes the maximal increment vanish.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

open Filter Set
open scoped NNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

/-- The sums of squared exponential relative increments of a continuous
increasing path on a uniform mesh converge to zero; its total increasing
exponential variation also bounds every such sum. -/

theorem Renaud2019.Parisian.Bridges.continuousMonotoneExponentialMesh (f : ℝ≥0 → ℝ) (hf : Continuous f) (hm : Monotone f) (h0 : f 0 = 0) :
    let t (n i : ℕ) : ℝ≥0 := (i : ℝ≥0)/(n+1 : ℝ≥0)
    let S (n : ℕ) := ∑ i ∈ Finset.range (n+1), (Real.exp (f (t n (i+1))-f (t n i))-1)^2
    (∀ n, S n ≤ (Real.exp (f 1)-1)^2) ∧ Tendsto S atTop (𝓝 0) := by sorry
