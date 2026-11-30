-- Prove2me | Theorems.hex_c0.hex_1a.Thm_NullConeRadiative_spherical_thermal_trace
-- name    : NullConeRadiative.spherical_thermal_trace
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T03:10:48.670435+00:00
-- url     : https://prove2.me/theorems/c01a8235-6d36-5b85-a5f6-374d20d6c70d
-- title:
--   Sharp Bose thermal trace for the spherical radiative modes
-- statement:
--   Sum the bosonic log partition function over all spherical radial and angular modes, with both polarizations. It is finite at every positive inverse temperature t. Its product with t³ tends to 4π⁴/45 as t decreases to zero.
-- source:
--   Edwin Rosero, Theorem 6.2. The real-frequency sublevel estimate and its heat transform are combined with the Bose series and the value of the Riemann zeta function at four. This yields the thermal constant required to optimize the large-area entropy bound. https://doi.org/10.5281/zenodo.24607081

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Topology.Algebra.InfiniteSum.Real

open Real Filter Set
open scoped Topology

theorem NullConeRadiative.spherical_thermal_trace :
    let Mode := (_ : ℕ) × (q : ℕ) × (Fin (2*(q+2)+1) × Fin 2)
    let ω := fun i : Mode => Real.sqrt (((i.1:ℝ)+1)^2 + ((i.2.1:ℝ)+1)*((i.2.1:ℝ)+4))
    let b := fun (t : ℝ) (i : Mode) => -Real.log (1-Real.exp (-(t*ω i)))
    (∀ t > 0, Summable (b t)) ∧
      Tendsto (fun t : ℝ => t^3 * ∑' i, b t i) (𝓝[>] 0) (𝓝 (4*Real.pi^4/45)) := by sorry
