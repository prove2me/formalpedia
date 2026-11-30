-- Prove2me | Theorems.hex_5a.hex_f2.Thm_NullConeRadiative_spherical_real_frequency_sublevels
-- name    : NullConeRadiative.spherical_real_frequency_sublevels
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T03:02:48.78525+00:00
-- url     : https://prove2.me/theorems/5af2d85d-9171-4436-a1c3-f0f215f9ef5a
-- title:
--   Exact spherical mode sublevels at every real frequency cutoff
-- statement:
--   Index both graviton polarizations and the full angular multiplicity for each spherical radial frequency. Every real sublevel is the specified finite set of modes. For x ≥ 0 its count differs from (4/3)x³ by at most (200/3)(x+1)². Every frequency is at least one in unscaled units.
-- source:
--   Edwin Rosero, Theorem 6.2. The real-frequency sublevel count includes every radial and angular label exactly once per polarization and magnetic label. It extends the accepted integer count to the actual spectral counting function used in the heat trace. https://doi.org/10.5281/zenodo.24607081

import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Prod

open Finset

theorem NullConeRadiative.spherical_real_frequency_sublevels :
    let Mode := (_ : ℕ) × (q : ℕ) × (Fin (2*(q+2)+1) × Fin 2)
    let ω := fun i : Mode => Real.sqrt (((i.1:ℝ)+1)^2 + ((i.2.1:ℝ)+1)*((i.2.1:ℝ)+4))
    (∀ i, 1 ≤ ω i) ∧ ∃ S : ℝ → Finset Mode,
      (∀ x i, i ∈ S x ↔ ω i ≤ x) ∧
      ∀ x ≥ 0, |3*((S x).card:ℝ) - 4*x^3| ≤ 200*(x+1)^2 := by sorry
