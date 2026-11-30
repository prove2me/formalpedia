-- Prove2me | Theorems.hex_c9.hex_fa.Thm_Kyprianou_Ch06_spectrallyNegativeStablePositivityAndSupremumV2
-- name    : Kyprianou.Ch06.spectrallyNegativeStablePositivityAndSupremumV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T20:48:43.785756+00:00
-- url     : https://prove2.me/theorems/c9fab2ac-5467-5424-89c7-fa7bbddaad2b
-- title:
--   Exercise 6.6: stable positivity and the supremum Mittag-Leffler transform (source and measurability correction)
-- statement:
--   For a spectrally negative stable Lévy process of index 1<α<2 normalised to Laplace exponent ψ(λ)=λ^α, show (i) that the ascending ladder-time exponent is proportional to θ^(1/α) and P(X_t≥0)=1/α for each t>0, and (ii) that E exp(-θ sup_{s≤t}X_s) equals the convergent Mittag-Leffler series Σₙ(-θ t^(1/α))^n/Γ(1+n/α). Correct the printed t≥0 positivity claim at t=0; retain the full t≥0 transform claim. Use the actual killed transform and conclude no killing, in the usual Lévy filtration.
-- source:
--   Kyprianou (2006), Exercise 6.6(i)–(ii), printed p. 176; two-up PDF p. 93. T=0 boundary correction documented in source issues.

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch06

/-- Exercise 6.6: a spectrally negative stable Levy process of index
1 < alpha < 2 and unit Laplace scale. The ascending ladder-time
exponent has power 1/alpha up to local-time normalisation, the
positivity probability is 1/alpha at every STRICTLY positive time,
and the supremum has the Mittag-Leffler Laplace transform. -/
theorem spectrallyNegativeStablePositivityAndSupremumV2
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal)
    (alpha : Real) (kappa : NNReal → Real)
    (hAlpha : 1 < alpha ∧ alpha < 2)
    (hX : IsRealLevyProcess P X)
    (hStable : ∀ (t : NNReal) (lambda : Real), 0 ≤ lambda →
      (∫ omega,
        Real.exp (lambda * X t omega) ∂P) =
        Real.exp ((t : Real) * (lambda ^ alpha)))
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real) (B : Set Omega),
      (∀ i, MeasurableSet (A i)) → @MeasurableSet Omega (F s) B →
      P {omega | omega ∈ B ∧
        (∀ i : Fin k, X (s + times i) omega - X s omega ∈ A i)} =
        P B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i})
    (hKappa : ∀ (s q : NNReal),
      (∫ omega,
        let tau := inverseLocalTime L s omega
        if tau = ⊤ then (0 : Real) else
          Real.exp (-((q : Real) * (↑(tau.untopD 0) : Real))) ∂P) =
        Real.exp (-(s : Real) * kappa q)) :
    (∀ᵐ omega ∂P, ∀ s : NNReal, inverseLocalTime L s omega ≠ ⊤) ∧
    (∃ c : Real, 0 < c ∧
      ∀ q : NNReal, kappa q = c * ((q : Real) ^ (1 / alpha))) ∧
    (∀ t : NNReal, 0 < t →
      P {omega | 0 ≤ X t omega} =
        ENNReal.ofReal (1 / alpha)) ∧
    (∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega,
        Real.exp (-theta * runningMaximum X t omega) ∂P) =
        ∑' n : Nat,
          ((-theta * ((t : Real) ^ (1 / alpha))) ^ n) /
            Real.Gamma (1 + (n : Real) / alpha)) := by
  sorry

end Kyprianou.Ch06
