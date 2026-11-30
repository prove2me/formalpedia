-- Prove2me | Theorems.hex_c8.hex_29.Thm_NullConeRadiative_finite_spherical_fock_sublevels
-- name    : NullConeRadiative.finite_spherical_fock_sublevels
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T01:14:37.811882+00:00
-- url     : https://prove2.me/theorems/c8292237-8501-59fa-ac2d-3aff0c601626
-- title:
--   Finite radiative occupation spectrum for the spherical null-cone frequencies
-- statement:
--   For every finite area parameter s>0 and every energy E, only finitely many bosonic occupation vectors have energy at most E in the stated spherical spectrum. The indices are j at least 2, k at least 1, all 2j+1 magnetic states, and two polarizations. This includes the no-collapse energy 2/pi.
-- source:
--   Edwin Rosero, Theorem 6.2, finite-rank part for the spherical radiative oscillator model. The frequencies are sqrt(k^2+(j-1)(j+2))/s. Finite coordinate sublevels give a finite Fock basis below any cutoff. The partition-function bound and its large-area asymptotic are separate conclusions. https://doi.org/10.5281/zenodo.24607081

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Prod

theorem NullConeRadiative.finite_spherical_fock_sublevels (s : ℝ) (hs : 0 < s) :
    let Mode := (j : ℕ) × (ℕ × Fin (2*(j+2)+1) × Fin 2)
    let freq := fun (i : Mode) =>
      Real.sqrt (((i.2.1 : ℝ)+1)^2 + ((i.1 : ℝ)+1)*((i.1 : ℝ)+4)) / s
    ∀ E : ℝ, Finite {n : Mode →₀ ℕ // n.sum (fun i k => (k : ℝ) * freq i) ≤ E} := by sorry
