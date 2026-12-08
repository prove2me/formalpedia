-- Prove2me | Theorems.hex_b3.hex_d8.Thm_AgnGaussTomo_coherent_fock_gaussian
-- name    : AgnGaussTomo.coherent_fock_gaussian
-- status  : Proved
-- author  : @Senrui Chen
-- created : 2026-12-08T21:59:16.894778+00:00
-- url     : https://prove2.me/theorems/b3d832de-43ab-5186-a570-f27ef2d81ab0
-- title:
--   Explicit complex-amplitude multimode coherent vector and its quadrature moments
-- statement:
--   The normalized product exponential vector of arbitrary complex displacement z is a pure n-mode Gaussian. Its Fock coefficients are exp(−|z|²/2) times normalized monomials, its grouped quadrature mean is sqrt(2) times the real and imaginary parts of z, and its covariance is the vacuum covariance I/2. The conventions are shared by the coherent-state Husimi transform and the Bargmann chart of the mission.
-- source:
--   Arulandu, Chen, Chen, Li, and Ma, Finding Gaussian Structure in Bosonic States, Section 2.2, Fact 2.4. Explicit displacement of vacuum and its characteristic function from earlier BosonicResources calibration and classical measurement certificates.

import Mathlib
import Definitions.hex_5b.hex_8f.Def_BosonicLearn_IsGaussianState
open QAlgorithms.Papers.Independent.Dependency50.P33 (State rankOne)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.RealRegisters (Hilbert)
open BosonicLearn

namespace AgnGaussTomo

theorem coherent_fock_gaussian {n : ℕ} (z : Fin n → ℂ) :
    ∃ (ρ : State (Occupation (Fin n))) (v : Hilbert (Occupation (Fin n))), ‖v‖=1 ∧
      (∀ u, v u = ∏ j, (Real.exp (-Complex.normSq (z j) / 2) : ℂ) * (z j)^(u j) /
        (Real.sqrt ((u j).factorial : ℝ) : ℂ)) ∧ ρ.coefficients = rankOne v ∧
      IsGaussianState ρ (Sum.elim (fun j => Real.sqrt 2 * (z j).re) (fun j => Real.sqrt 2 * (z j).im))
        ((1/2:ℝ) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)) := by sorry

end AgnGaussTomo
