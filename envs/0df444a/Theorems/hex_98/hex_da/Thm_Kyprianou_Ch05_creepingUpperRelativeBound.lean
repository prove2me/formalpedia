-- Prove2me | Theorems.hex_98.hex_da.Thm_Kyprianou_Ch05_creepingUpperRelativeBound
-- name    : Kyprianou.Ch05.creepingUpperRelativeBound
-- status  : Open
-- author  : @Jonats Zerep
-- created : 2026-11-27T01:14:07.191475+00:00
-- url     : https://prove2.me/theorems/98da9f60-f375-5fae-9ab6-77cb53c569d2
-- title:
--   Theorem 5.7 (creeping, upper): relative-error bound creeping at most (d+delta) times potential
-- statement:
--   Under the hypotheses of Kyprianou Theorem 5.7 with positive drift, for every $\delta>0$ the creeping probability at level $x$ is eventually at most $(d+\delta)$ times the unit potential interval mass $(U\,0)(x,x+1]$. This is the relative-error (limsup) form of the upper half of the creeping density relation: the ratio of creeping mass to potential mass has limsup at most $d$.
-- source:
--   Kyprianou (2006), first edition, Theorem 5.7, printed p. 121 (creeping conjunct), via Corollary 5.3, p. 114.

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
/-- Relative-error upper form of the creeping density relation: the creeping
probability is eventually at most (d + delta) times the unit potential mass. -/
theorem creepingUpperRelativeBound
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
    (hPotLim : ∀ y : Real, 0 < y →
      Tendsto (fun x : Real => ((U 0) (Set.Ioc x (x + y))).toReal)
        atTop (nhds (y / (∫ omega, Y 1 omega ∂P))))
    (hd : 0 < d) :
  ∀ δ : Real, 0 < δ → ∀ᶠ x : Real in atTop,
    creepingProbability P Y death x ≤ (d + δ) * ((U 0) (Set.Ioc x (x + 1))).toReal := by
  sorry
end Kyprianou.Ch05
