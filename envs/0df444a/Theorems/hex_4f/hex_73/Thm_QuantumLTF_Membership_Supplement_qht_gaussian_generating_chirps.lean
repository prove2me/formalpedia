-- Prove2me | Theorems.hex_4f.hex_73.Thm_QuantumLTF_Membership_Supplement_qht_gaussian_generating_chirps
-- name    : QuantumLTF.Membership.Supplement.qht_gaussian_generating_chirps
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-06T21:53:48.514506+00:00
-- url     : https://prove2.me/theorems/4f73462f-3a72-5a12-98e1-4ae4e0dafeb8
-- title:
--   Exact continuous three-chirp action on the Hermite generating function
-- statement:
--   For half-time absolute value at most pi/2, conjugate the two momentum chirps by the continuous Fourier transform and perform the Gaussian integrations. The width returns to one, the generating parameter is multiplied by the number exp(-it), and the overall amplitude is multiplied by exp(-it/2), using the continuous complex square-root branch.
-- source:
--   Hermite circuit formalization for Theorem 5.2 of Krivcenko, Nguyen and de Wolf, arXiv:2609.40331v3

import Mathlib
open MeasureTheory
open scoped FourierTransform
set_option autoImplicit false
open Complex

theorem QuantumLTF.Membership.Supplement.qht_gaussian_generating_chirps (t : ℝ) (ht : |t| ≤ Real.pi/2) (s : ℂ) :
    let r := Real.tan (t/2)
    let G := fun (z : ℂ) (x : ℝ) =>
      Complex.exp (-(Real.pi:ℂ)*x^2+2*(Real.sqrt Real.pi:ℂ)*x*z-z^2/2)
    let L := fun (b : ℝ) (f : ℝ → ℂ) (x : ℝ) =>
      Complex.exp (-(Real.pi:ℂ)*Complex.I*(b:ℂ)*x^2)*f x
    let P := fun (b : ℝ) (f : ℝ → ℂ) => 𝓕 (L b (fun x => 𝓕 f (-x)))
    P r (L (Real.sin t) (P r (G s))) =
      fun x => Complex.exp (-(t:ℂ)*Complex.I/2)*G (Complex.exp (-(t:ℂ)*Complex.I)*s) x := by sorry
