-- Prove2me | Theorems.hex_79.hex_b2.Thm_Kyprianou_Ch05_passageWeakLimitImpliesPositiveRatioLimitsV1
-- name    : Kyprianou.Ch05.passageWeakLimitImpliesPositiveRatioLimitsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T19:17:00.215173+00:00
-- url     : https://prove2.me/theorems/79b215fb-edad-5e97-95b3-9b11b96df650
-- title:
--   Positive Laplace ratio limits from weak passage convergence
-- statement:
--   The scaled passage transform and the exponent scaling bounds force positive limits for every ratio at scales at least one.
-- source:
--   Kyprianou (2006), Exercise 5.7

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
open MeasureTheory Filter Set ProbabilityTheory Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.passageWeakLimitImpliesPositiveRatioLimitsV1 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real) (U : Real → Measure Real)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) = Real.exp (-(t : Real) * Phi theta))
    (hLeft : IsLeftLimitVersion P Y Yleft) (hPotential : IsKilledPotentialFamily P Y death U)
    (h1 : 0 < Phi 1) (l k : Filter Real) [l.IsCountablyGenerated] [NeBot l]
    (hp : ∀ᶠ t in l, 0 < t)
    (hscale : ∀ y : Real, 0 < y → Tendsto (fun t => t*y) l l)
    (mu : Measure (Real × Real)) [IsProbabilityMeasure mu]
    (hW : ∀ f : Real × Real → Real, IsBoundedContinuousTest f →
      Tendsto (fun x => ∫ w in {w : Omega | PassageFinite Y death x w},
        f (Yleft (passageFiniteTime Y death x w) w / x,
          passageOvershoot Y death x w / x) ∂P) l (nhds (∫ z, f z ∂mu)))
    (hinv : Tendsto (fun s : Real => s⁻¹) k l) :
    ∀ a : Real, 1 ≤ a → ∃ r : Real, 0 < r ∧
      Tendsto (fun s => Phi (a*s)/Phi s) k (nhds r) := by sorry
