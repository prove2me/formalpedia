-- Prove2me | Theorems.hex_4b.hex_17.Thm_Kyprianou_Ch05_jointAssemblyLowerWindowBound
-- name    : Kyprianou.Ch05.jointAssemblyLowerWindowBound
-- status  : Open
-- author  : @Jonats Zerep
-- created : 2026-11-27T02:16:47.1076+00:00
-- url     : https://prove2.me/theorems/4b17ff0e-59fa-4a1c-a83c-3f89d3771f5b
-- title:
--   Theorem 5.7 (assembly lower): comparison with atom plus window-truncated jump integral
-- statement:
--   Under the hypotheses of Kyprianou Theorem 5.7, assuming the vanishing-test limit and the creeping limit, for every bounded continuous test $f$ and every $\varepsilon>0$ the passage test expectation at level $x$ is eventually at most $\varepsilon$ below the creeping atom plus the window-truncated jump term (outer integral over $y\in[0,x]$). This isolates the localisation/renewal convergence on the growing window from the tail of the jump integral.
-- source:
--   Kyprianou (2006), first edition, Theorem 5.7, printed p. 121, via Corollary 5.3, p. 114.

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch05
/-- Assembly lower half against atom plus window-truncated jump term. -/
theorem jointAssemblyLowerWindowBound
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real)
    (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega, Real.exp (-theta * Y t omega) ∂P) =
        Real.exp (-(t : Real) * Phi theta))
    (hLeft : IsLeftLimitVersion P Y Yleft)
    (U : Real → Measure Real)
    (hPotential : IsKilledPotentialFamily P Y death U)
    (hFiniteMean : Integrable (Y (1 : NNReal)) P)
    (hPositiveMean : 0 < ∫ omega, Y 1 omega ∂P)
    (hNonLattice : NonLatticeMeasure (U 0))
    (hVan : ∀ f : Real × Real → Real, IsBoundedContinuousTest f → f (0, 0) = 0 →
     Tendsto (fun x : Real => passageTestExpectation P Y Yleft death x f) atTop
       (nhds ((1 / (∫ omega, Y 1 omega ∂P)) * (∫ y in Set.Ici (0 : Real), ∫ z in Set.Ioi y, f (z - y, y) ∂Pi ∂volume))))
    (hCreep : Tendsto (fun x : Real => creepingProbability P Y death x) atTop (nhds (d / (∫ omega, Y 1 omega ∂P)))) :
  ∀ f : Real × Real → Real, IsBoundedContinuousTest f → ∀ ε : Real, 0 < ε → ∀ᶠ x : Real in atTop, d / (∫ omega, Y 1 omega ∂P) * f (0, 0) + (1 / (∫ omega, Y 1 omega ∂P)) * (∫ y in Set.Icc (0 : Real) x, ∫ z in Set.Ioi y, f (z - y, y) ∂Pi ∂volume) - ε ≤ passageTestExpectation P Y Yleft death x f := by
  sorry
end Kyprianou.Ch05
