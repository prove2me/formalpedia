-- Prove2me | Theorems.hex_da.hex_b4.Thm_Kyprianou_Ch06_compoundPoissonWienerHopfComplementaryTies
-- name    : Kyprianou.Ch06.compoundPoissonWienerHopfComplementaryTies
-- status  : Open
-- author  : @WillR
-- created : 2026-11-28T20:48:49.543326+00:00
-- url     : https://prove2.me/theorems/dab40cce-e688-56f2-aa08-3eac11a5bd58
-- title:
--   Compound-Poisson Wiener–Hopf factorisation: complementary strict and weak extrema
-- statement:
--   For an independent measurable exponential horizon and a compound Poisson process (including zero), last maximum/first minimum and first maximum/last minimum are the complementary time conventions. For either choice, the two pieces are independent, infinitely divisible and dual; their joint characteristic product and analytically continued Laplace ratios use the correctly allocated zero-spatial-axis Frullani terms, with common normalisation and boundary product.
-- source:
--   Kyprianou (2006), Chapter 6, pp. 167–168, remarks after Corollary 6.19, equations (6.26)–(6.27).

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

/-- Compound-Poisson remarks after Corollary 6.19: the two complementary
first/last extrema conventions allocate the entire zero-axis mass to
exactly one factor. Normalise the signed Frullani exponents at (1,0).
This is a separate result; the numbered Theorem 6.16 is noncompound. -/
theorem compoundPoissonWienerHopfComplementaryTies
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (e : Omega → NNReal) (p : Real)
    (psi : Real → Complex)
    (hp : 0 < p)
    (hX : IsRealLevyProcess P X)
    (hCompound : IsCompoundPoissonProcess P X)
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
        Complex.exp (-(↑(t : Real) : Complex) * psi theta)) :
    let high : Omega → Real := fun omega =>
      runningMaximum X (e omega) omega
    let low : Omega → Real := fun omega =>
      -runningMaximum (fun t w => -X t w) (e omega) omega
    let maxEpochs : Omega → Set NNReal := fun omega =>
      {r : NNReal | r ≤ e omega ∧
        ∀ eps : Real, 0 < eps → ∃ u : NNReal, u ≤ e omega ∧
          |(u : Real) - (r : Real)| < eps ∧ high omega - eps < X u omega}
    let minEpochs : Omega → Set NNReal := fun omega =>
      {r : NNReal | r ≤ e omega ∧
        ∀ eps : Real, 0 < eps → ∃ u : NNReal, u ≤ e omega ∧
          |(u : Real) - (r : Real)| < eps ∧ X u omega < low omega + eps}
    ∀ weakUp : Bool,
    let G : Omega → NNReal := fun omega =>
      if weakUp then sSup (maxEpochs omega) else sInf (maxEpochs omega)
    let D : Omega → NNReal := fun omega =>
      if weakUp then sInf (minEpochs omega) else sSup (minEpochs omega)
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
    (∀ᵐ omega ∂P, G omega ≤ e omega ∧ D omega ≤ e omega) ∧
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
    ∃ kappa kappaHat : Complex → Complex → Complex,
      ContinuousOn (fun ab : Complex × Complex => kappa ab.1 ab.2)
        {ab | 0 ≤ ab.1.re ∧ 0 ≤ ab.2.re} ∧
      ContinuousOn (fun ab : Complex × Complex => kappaHat ab.1 ab.2)
        {ab | 0 ≤ ab.1.re ∧ 0 ≤ ab.2.re} ∧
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
    (
       (∀ alpha beta : Complex, 0 < alpha.re → 0 ≤ beta.re →
         kappa alpha beta =
           Complex.exp (
             ∫ t in Set.Ioi (0 : Real),
               ∫ omega,
                 if (if weakUp then 0 ≤ X t.toNNReal omega else 0 < X t.toNNReal omega) then
                   (Complex.exp (↑(-t) : Complex) -
                     Complex.exp (
                       -(alpha * (↑t : Complex)) -
                       (beta *
                         (↑(X t.toNNReal omega) : Complex)))) /
                     (↑t : Complex)
                 else (0 : Complex) ∂P ∂volume)) ∧
       (∀ alpha beta : Complex, 0 < alpha.re → 0 ≤ beta.re →
         kappaHat alpha beta =
           Complex.exp (
             ∫ t in Set.Ioi (0 : Real),
               ∫ omega,
                 if (if weakUp then X t.toNNReal omega < 0 else X t.toNNReal omega ≤ 0) then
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
           (↑r : Complex)) ∧
       (∀ theta : Real,
         psi theta =
           kappa 0 (-Complex.I * (↑theta : Complex)) *
             kappaHat 0 (Complex.I * (↑theta : Complex)))) := by
  sorry

end Kyprianou.Ch06
