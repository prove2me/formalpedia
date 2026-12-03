-- Prove2me | Theorems.hex_7b.hex_c2.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionTailMarginalV2
-- name    : Kyprianou.Ch06.Bridges.canonicalExcursionTailMarginalV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T02:36:41.262261+00:00
-- url     : https://prove2.me/theorems/7bc227b4-a35b-5cf8-8f33-fab53ea87497
-- title:
--   Tail marginal law from strong Markov at survival
-- statement:
--   Stopping at inverse local time and applying the strong Markov property, the shifted tail triple has law equal to survival times the actual law.
-- source:
--   Kyprianou (2006), Theorem 6.15, strict-tail regeneration e7998f18: tail-marginal core via inverse local time stop and strong Markov; pairs with conditional independence for full factorisation.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.canonicalExcursionTailMarginalV2
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal -> Omega -> Real)
    (F : NNReal -> MeasurableSpace Omega)
    (L : NNReal -> Omega -> NNReal)
    (hX : IsRealLevyProcess P X)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : forall (t : NNReal) (A : Set Omega), P A = 0 -> @MeasurableSet Omega (F t) A)
    (hAdapted : forall t : NNReal, @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : forall (s : NNReal) (k : Nat) (times : Fin k -> NNReal) (A : Fin k -> Set Real) (B : Set Omega), (forall i, MeasurableSet (A i)) -> @MeasurableSet Omega (F s) B -> P {omega | omega ∈ B /\ (forall i : Fin k, X (s + times i) omega - X s omega ∈ A i)} = P B * P {omega | forall i : Fin k, X (times i) omega ∈ A i}) :
    let life := totalLocalTimeV2 L
    let term := terminalExcursionV2 X L
    let config := preterminalExcursionConfigurationV2 X L
    let actual : Omega -> WithTop NNReal × Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2) := fun w => (life w, term w, config w)
    let tail (s : NNReal) (w : Omega) : WithTop NNReal × Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2) := (if life w = ⊤ then ⊤ else (((life w).untopD 0 - s : NNReal) : WithTop NNReal), term w, ((config w).restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).map (fun a => (a.1 - s, a.2)))
    forall (s : NNReal) (B : Set (WithTop NNReal × Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2))), MeasurableSet B -> P {w | (s : WithTop NNReal) < life w /\ tail s w ∈ B} = P {w | (s : WithTop NNReal) < life w} * P {w | actual w ∈ B} := by
  sorry
