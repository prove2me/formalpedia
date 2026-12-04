-- Prove2me | Theorems.hex_b3.hex_f9.Thm_normalizedWienerHopfEpochRealPairsV1
-- name    : normalizedWienerHopfEpochRealPairsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T14:55:42.181654+00:00
-- url     : https://prove2.me/theorems/b3f9aa35-50c1-5667-8f24-2dbafccb0df8
-- title:
--   Normalized real epoch-pair laws from Wiener–Hopf factorisation
-- statement:
--   At independent exponential time, the record-time/height and post-record-time/drawdown pairs have independent nonnegative realified laws with the actual killed ladder transform ratios. The normalised spatial boundary fixes the product of the two positive time exponents.
-- source:
--   Kyprianou Chapter 7, Theorem 7.7, normalized occupation bridge

import Mathlib
import Theorems.hex_93.hex_c1.Thm_Kyprianou_Ch06_wienerHopfFactorisationAllFourPartsV2
import Theorems.hex_8d.hex_94.Thm_normalizedLadderBoundaryDeterminesTimeProductV1
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
open Kyprianou.Ch06 ProbabilityTheory
open scoped NNReal Topology
open MeasureTheory Filter Set
open scoped ENNReal
set_option autoImplicit false

theorem normalizedWienerHopfEpochRealPairsV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ)
    (F : NNReal → MeasurableSpace Omega)
    (Lup Ldown : NNReal → Omega → NNReal)
    (e : Omega → NNReal) (p : ℝ)
    (psi : ℝ → ℂ) (kappa kappaHat : ℂ → ℂ → ℂ)
    (hp : 0 < p)
    (hX : IsRealLevyProcess P X)
    (hNonCompound : ¬ IsCompoundPoissonProcess P X)
    (hLup : IsAdmissibleLocalTimeAtMaximum P F X Lup)
    (hLdown : IsAdmissibleLocalTimeAtMaximum P F (fun t w => -X t w) Ldown)
    (hExpMeas : Measurable e)
    (hExp : ∀ t : NNReal, P {w | t < e w} =
      ENNReal.ofReal (Real.exp (-p * (t : ℝ))))
    (hInd : ∀ (m : Nat) (times : Fin m → NNReal) (A : Fin m → Set ℝ) (B : Set NNReal),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      P {w | e w ∈ B ∧ (∀ i : Fin m, X (times i) w ∈ A i)} =
        P {w | e w ∈ B} * P {w | ∀ i : Fin m, X (times i) w ∈ A i})
    (hPsi : ∀ (t : NNReal) (theta : ℝ),
      (∫ w, Complex.exp (Complex.I * (↑(theta * X t w) : ℂ)) ∂P) =
        Complex.exp (-(↑(t : ℝ) : ℂ) * psi theta))
    (hKappa : ∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ r : NNReal,
      (∫ w, let t := inverseLocalTime Lup r w
        if t = ⊤ then 0 else Complex.exp (-(a * (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) +
          b * (↑(runningMaximum X (t.untopD 0) w) : ℂ))) ∂P) =
        Complex.exp (-(↑(r : ℝ) : ℂ)*kappa a b))
    (hKappaHat : ∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ r : NNReal,
      (∫ w, let t := inverseLocalTime Ldown r w
        if t = ⊤ then 0 else Complex.exp (-(a * (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) +
          b * (↑(runningMaximum (fun s w => -X s w) (t.untopD 0) w) : ℂ))) ∂P) =
        Complex.exp (-(↑(r : ℝ) : ℂ)*kappaHat a b))
    (hHol : ∀ a : ℂ, 0 < a.re → DifferentiableOn ℂ (kappa a) {b : ℂ | 0 < b.re})
    (hHolHat : ∀ a : ℂ, 0 < a.re → DifferentiableOn ℂ (kappaHat a) {b : ℂ | 0 < b.re})
    (hCon : ContinuousOn (fun ab : ℂ × ℂ => kappa ab.1 ab.2) {ab | 0 ≤ ab.1.re ∧ 0 ≤ ab.2.re})
    (hConHat : ContinuousOn (fun ab : ℂ × ℂ => kappaHat ab.1 ab.2) {ab | 0 ≤ ab.1.re ∧ 0 ≤ ab.2.re})
    (hNonzero : ∃ theta : ℝ, psi theta ≠ 0)
    (hBoundary : ∀ theta : ℝ,
      kappa 0 (-Complex.I * (↑theta : ℂ)) * kappaHat 0 (Complex.I * (↑theta : ℂ)) = psi theta) :
    let high (w : Omega) := runningMaximum X (e w) w
    let G (w : Omega) := lastEpochAtRunningMaximum X (e w) w
    let A (w : Omega) : ℝ × ℝ := ((G w : ℝ),high w)
    let B (w : Omega) : ℝ × ℝ := (((e w - G w : NNReal) : ℝ),high w - X (e w) w)
    let mu := P.map A
    let nu := P.map B
    AEMeasurable A P ∧ AEMeasurable B P ∧
      (∀ᵐ z ∂mu, 0 ≤ z.1 ∧ 0 ≤ z.2) ∧ (∀ᵐ z ∂nu, 0 ≤ z.1 ∧ 0 ≤ z.2) ∧
      P.map (fun w => (A w,B w)) = mu.prod nu ∧
      (∀ q : ℝ, 0 < q → kappa (↑q : ℂ) 0 * kappaHat (↑q : ℂ) 0 = (↑q : ℂ)) ∧
      (∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
        kappa (↑(p+a) : ℂ) (↑b : ℂ) ≠ 0 ∧
        kappaHat (↑(p+a) : ℂ) (↑b : ℂ) ≠ 0 ∧
        (∫ z, Complex.exp (-(↑a : ℂ)*(↑z.1 : ℂ)-(↑b : ℂ)*(↑z.2 : ℂ)) ∂mu) =
          kappa (↑p : ℂ) 0 / kappa (↑(p+a) : ℂ) (↑b : ℂ) ∧
        (∫ z, Complex.exp (-(↑a : ℂ)*(↑z.1 : ℂ)-(↑b : ℂ)*(↑z.2 : ℂ)) ∂nu) =
          kappaHat (↑p : ℂ) 0 / kappaHat (↑(p+a) : ℂ) (↑b : ℂ)) := by sorry
