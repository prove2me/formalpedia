-- Prove2me | Theorems.hex_93.hex_c1.Thm_Kyprianou_Ch06_wienerHopfFactorisationAllFourPartsV2
-- name    : Kyprianou.Ch06.wienerHopfFactorisationAllFourPartsV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T20:38:44.898199+00:00
-- url     : https://prove2.me/theorems/93c1d7ef-b750-5578-83ec-6f46572fa6c5
-- title:
--   Theorem 6.16: complete four-part Wiener–Hopf factorisation (measurable clock and completed extrema)
-- statement:
--   The central Chapter 6 result for every real Lévy process other than compound Poisson: (i) prove independence and infinite divisibility of the maximum-time/maximum-height pair and the remaining time/position pair at an independent exponential time, identifying their characteristic product p/(p−iϑ+Ψ(θ)); (ii) prove BOTH analytically continued Laplace transforms as ratios of the ascending and descending ladder exponents; (iii) identify BOTH ladder exponents through the full Spitzer–Frullani integrals on strictly positive and strictly negative spatial half-lines, with nonzero normalisation constants; (iv) establish κ(0,−iθ)κ̂(0,iθ)=kΨ(θ) up to a positive scalar. Ladder exponents are required to obey their actual inverse-local-time/height laws. The ascending and descending ladder exponents are constrained by their COMPLETE complex-valued Laplace semigroup laws at every alpha,beta with nonnegative real part and every time, and by holomorphic/continuous extension conditions. The last maximum epoch uses running-maximum contacts before the observation time; its supremum includes left-limit attainment at downward jumps. The analyticity conditions are in the spatial Laplace argument beta, with positive real part of the time-Laplace parameter alpha, as specified after (6.16). Independent exponential time is measurable; completed-graph extrema account for left limits and the descending law is explicit. Both signed formulas hold on the valid complex domain, with a common normalisation for the boundary and positive-time products.
-- source:
--   Kyprianou (2006), Theorem 6.16(i)–(iv), printed pp. 158–159; physical PDF p. 84; proof pp. 161–167.

import Mathlib
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_55.hex_ae.Def_Kyprianou_Ch06_AdmissibleWienerHopfFactor
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch06

/-- Theorem 6.16, source-complete Wiener-Hopf factorisation. The
positive/negative time-position pairs at independent exponential time
are independent and infinitely divisible, with characteristic product.
The two transforms equal ratios of the actual ascending/descending
bivariate ladder exponents. Both exponents have the spatially signed
Frullani integrals up to constants, and their boundary factors multiply
to the characteristic exponent up to a positive normalisation. -/
theorem wienerHopfFactorisationAllFourPartsV2
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (Lup Ldown : NNReal → Omega → NNReal)
    (e : Omega → NNReal) (p : Real)
    (psi : Real → Complex)
    (kappa kappaHat : Complex → Complex → Complex)
    (hp : 0 < p)
    (hX : IsRealLevyProcess P X)
    (hNonCompound : ¬ IsCompoundPoissonProcess P X)
    (hLup : IsAdmissibleLocalTimeAtMaximum P F X Lup)
    (hLdown :
      IsAdmissibleLocalTimeAtMaximum P F
        (fun t omega => -X t omega) Ldown)
    (hExpMeas : Measurable e)
    (hExp : ∀ t : NNReal,
      P {omega | t < e omega} =
        ENNReal.ofReal (Real.exp (-p * (t : Real))))
    (hExpIndependent : ∀ (m : Nat) (times : Fin m → NNReal)
      (A : Fin m → Set Real) (B : Set NNReal),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      P {omega | e omega ∈ B ∧
        (∀ i : Fin m, X (times i) omega ∈ A i)} =
        P {omega | e omega ∈ B} *
        P {omega | ∀ i : Fin m, X (times i) omega ∈ A i})
    (hPsi : ∀ (t : NNReal) (theta : Real),
      (∫ omega,
        Complex.exp (Complex.I *
          (↑(theta * X t omega) : Complex)) ∂P) =
        Complex.exp (-(↑(t : Real) : Complex) * psi theta))
    (hKappa : ∀ (alpha beta : Complex),
      0 ≤ alpha.re → 0 ≤ beta.re → ∀ t : NNReal,
      (∫ omega,
        let tau := inverseLocalTime Lup t omega
        if tau = ⊤ then (0 : Complex)
        else Complex.exp (
          -alpha * (↑((tau.untopD 0 : NNReal) : Real) : Complex) -
          beta * (↑(runningMaximum X (tau.untopD 0) omega) : Complex))
          ∂P) =
        Complex.exp (-(↑(t : Real) : Complex) * kappa alpha beta))
    (hKappaHat : ∀ (alpha beta : Complex),
      0 ≤ alpha.re → 0 ≤ beta.re → ∀ t : NNReal,
      (∫ omega,
        let tau := inverseLocalTime Ldown t omega
        if tau = ⊤ then (0 : Complex)
        else Complex.exp (
          -alpha * (↑((tau.untopD 0 : NNReal) : Real) : Complex) -
          beta * (↑(runningMaximum (fun s w => -X s w)
            (tau.untopD 0) omega) : Complex))
          ∂P) =
        Complex.exp (-(↑(t : Real) : Complex) * kappaHat alpha beta))
    (hKappaHolomorphic : ∀ alpha : Complex, 0 < alpha.re →
      DifferentiableOn Complex (fun beta => kappa alpha beta)
        {beta : Complex | 0 < beta.re})
    (hKappaHatHolomorphic : ∀ alpha : Complex, 0 < alpha.re →
      DifferentiableOn Complex (fun beta => kappaHat alpha beta)
        {beta : Complex | 0 < beta.re})
    (hKappaContinuous : ContinuousOn
      (fun ab : Complex × Complex => kappa ab.1 ab.2)
      {ab | 0 ≤ ab.1.re ∧ 0 ≤ ab.2.re})
    (hKappaHatContinuous : ContinuousOn
      (fun ab : Complex × Complex => kappaHat ab.1 ab.2)
      {ab | 0 ≤ ab.1.re ∧ 0 ≤ ab.2.re}) :
    let high : Omega → Real := fun omega =>
      runningMaximum X (e omega) omega
    let low : Omega → Real := fun omega =>
      -runningMaximum (fun t w => -X t w) (e omega) omega
    -- The compact completed graph admits an extremum even at a left limit.
    let G : Omega → NNReal := fun omega =>
      sSup {r : NNReal | r ≤ e omega ∧
        ∀ eps : Real, 0 < eps → ∃ u : NNReal, u ≤ e omega ∧
          |(u : Real) - (r : Real)| < eps ∧ high omega - eps < X u omega}
    let D : Omega → NNReal := fun omega =>
      sSup {r : NNReal | r ≤ e omega ∧
        ∀ eps : Real, 0 < eps → ∃ u : NNReal, u ≤ e omega ∧
          |(u : Real) - (r : Real)| < eps ∧ X u omega < low omega + eps}
    let positivePair : Omega → NNReal × Real := fun omega =>
      (G omega, high omega)
    let negativePair : Omega → NNReal × Real := fun omega =>
      (e omega - G omega, X (e omega) omega - high omega)
    let muPlus : Measure (NNReal × Real) :=
      Measure.map positivePair P
    let muMinus : Measure (NNReal × Real) :=
      Measure.map negativePair P
    AEMeasurable positivePair P ∧ AEMeasurable negativePair P ∧
    AEMeasurable (fun omega => (D omega, low omega)) P ∧
    (∀ᵐ omega ∂P,
      G omega ≤ e omega ∧ D omega ≤ e omega ∧
      G omega = lastEpochAtRunningMaximum X (e omega) omega ∧
      D omega = lastEpochAtRunningMinimum X (e omega) omega) ∧
    Measure.map negativePair P =
      Measure.map (fun omega => (D omega, low omega)) P ∧
    -- (i) Spatial support, infinite divisibility, and independence
    (IsAdmissibleWienerHopfFactor true muPlus ∧
     IsAdmissibleWienerHopfFactor false muMinus ∧
     (∀ A B : Set (NNReal × Real),
       MeasurableSet A → MeasurableSet B →
       P {omega | positivePair omega ∈ A ∧
         negativePair omega ∈ B} =
         P {omega | positivePair omega ∈ A} *
         P {omega | negativePair omega ∈ B}) ∧
     (∀ (vartheta theta : Real),
       (∫ omega,
         Complex.exp (Complex.I *
           (↑(vartheta * (G omega : Real) +
             theta * high omega) : Complex)) ∂P) *
       (∫ omega,
         Complex.exp (Complex.I *
           (↑(vartheta * (e omega - G omega : NNReal) +
             theta * (X (e omega) omega - high omega)) : Complex)) ∂P) =
         (↑p : Complex) /
           ((↑p : Complex) -
             Complex.I * (↑vartheta : Complex) + psi theta))) ∧
    -- (ii) Analytically continued ascending and descending ladder factors
    ((∀ alpha beta : Complex, 0 ≤ alpha.re → 0 ≤ beta.re →
       kappa ((↑p : Complex) + alpha) beta ≠ 0 ∧
       kappaHat ((↑p : Complex) + alpha) beta ≠ 0 ∧
       (∫ omega,
         Complex.exp (-alpha * (↑(G omega : Real) : Complex) -
           beta * (↑(high omega) : Complex)) ∂P) =
         kappa (↑p : Complex) 0 /
           kappa ((↑p : Complex) + alpha) beta ∧
       (∫ omega,
         Complex.exp (-alpha *
           (↑((e omega - G omega : NNReal) : Real) : Complex) +
           beta * (↑(X (e omega) omega - high omega) : Complex))
           ∂P) =
         kappaHat (↑p : Complex) 0 /
           kappaHat ((↑p : Complex) + alpha) beta)) ∧
    -- (iii) Both complete spatially signed Frullani formulae
    (∃ kPos kNeg : Real, 0 < kPos ∧ 0 < kNeg ∧
       (∀ alpha beta : Complex, 0 < alpha.re → 0 ≤ beta.re →
         kappa alpha beta =
           (↑kPos : Complex) * Complex.exp (
             ∫ t in Set.Ioi (0 : Real),
               ∫ omega,
                 if 0 < X t.toNNReal omega then
                   (Complex.exp (↑(-t) : Complex) -
                     Complex.exp (
                       -(alpha * (↑t : Complex)) -
                       (beta *
                         (↑(X t.toNNReal omega) : Complex)))) /
                     (↑t : Complex)
                 else (0 : Complex) ∂P ∂volume)) ∧
       (∀ alpha beta : Complex, 0 < alpha.re → 0 ≤ beta.re →
         kappaHat alpha beta =
           (↑kNeg : Complex) * Complex.exp (
             ∫ t in Set.Ioi (0 : Real),
               ∫ omega,
                 if X t.toNNReal omega < 0 then
                   (Complex.exp (↑(-t) : Complex) -
                     Complex.exp (
                       -(alpha * (↑t : Complex)) +
                       (beta *
                         (↑(X t.toNNReal omega) : Complex)))) /
                     (↑t : Complex)
                 else (0 : Complex) ∂P ∂volume)) ∧
       -- (iv) The same normalisation controls the product and boundary.
       (∀ r : Real, 0 < r →
         kappa (↑r : Complex) 0 * kappaHat (↑r : Complex) 0 =
           (↑(kPos * kNeg * r) : Complex)) ∧
       (∀ theta : Real,
         (↑(kPos * kNeg) : Complex) * psi theta =
           kappa 0 (-Complex.I * (↑theta : Complex)) *
             kappaHat 0 (Complex.I * (↑theta : Complex)))) := by
  sorry

end Kyprianou.Ch06
