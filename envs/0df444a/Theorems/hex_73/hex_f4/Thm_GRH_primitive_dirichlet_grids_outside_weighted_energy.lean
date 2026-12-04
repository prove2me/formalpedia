-- Prove2me | Theorems.hex_73.hex_f4.Thm_GRH_primitive_dirichlet_grids_outside_weighted_energy
-- name    : GRH.primitive_dirichlet_grids_outside_weighted_energy
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-26T18:07:25.550412+00:00
-- url     : https://prove2.me/theorems/73f495ca-857d-4138-892b-80add7137625
-- title:
--   Primitive Dirichlet grids beyond the weighted autocorrelation certificates
-- statement:
--   Supply the target finite grids at primitive nonprincipal characters after the arithmetic tests and explicitly covered divisor levels have been removed.
-- source:
--   Derived for the centered Möbius theorem in the Masullo mission. https://prove2.me/theorems/5000f709-1ce6-4ce6-a1ad-637c5b963006

import Definitions.hex_80.hex_fa.Def_GRH_DirichletGrid
import Definitions.hex_74.hex_d4.Def_GRH_DirichletPeriod
import Definitions.hex_45.hex_56.Def_GRH_WeightedEnergy

theorem GRH.primitive_dirichlet_grids_outside_weighted_energy
    (d : ℕ) [NeZero d] (ψ : DirichletCharacter ℂ d) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    (h : ℕ) (hgap : ¬ GRH.DirichletPeriod.Covers d
      (1/2 + ((0.8749570698:ℝ)-1/2)/((h:ℝ)+1)) ((h:ℝ)+1))
    (hweight : ¬ GRH.DirichletPrefix.Covers d
      (1/2 + ((0.8749570698:ℝ)-1/2)/((h:ℝ)+1)) (0.8749570698:ℝ) ((h:ℝ)+1))
    (hmoment : ¬ GRH.CharacterMoment.Covers d
      (1/2 + ((0.8749570698:ℝ)-1/2)/((h:ℝ)+1)) (0.8749570698:ℝ) ((h:ℝ)+1))
    (henergy : ¬ GRH.WeightedEnergy.Covers d
      (1/2 + ((0.8749570698:ℝ)-1/2)/((h:ℝ)+1)) (0.8749570698:ℝ) ((h:ℝ)+1)) :
    ∃ m : ℕ, GRH.DirichletGrid.Passes ψ
      (1/2 + ((0.8749570698:ℝ)-1/2)/((h:ℝ)+1)) (0.8749570698:ℝ) ((h:ℝ)+1) m := by sorry
