-- Prove2me | Theorems.hex_8c.hex_62.Thm_Kyprianou_Ch06_Bridges_zeroKillingPRMFromStoppedCouplingV3
-- name    : Kyprianou.Ch06.Bridges.zeroKillingPRMFromStoppedCouplingV3
-- status  : Open
-- author  : @WillR
-- created : 2026-12-02T13:57:01.895632+00:00
-- url     : https://prove2.me/theorems/8c62e710-e4a2-5833-b9b8-0e93bd654d47
-- title:
--   Zero-killing PRM transfer from the stopped coupling
-- statement:
--   When the survival rate is zero, the killing label is infinite almost surely. If a stopped-state coupling carries a Poisson random measure whose restriction before the killing label is the observed configuration, then the observed configuration itself has that Poisson random measure law. This isolates the zero-killing transfer from the regenerative intensity construction.
-- source:
--   Source-faithful zero-killing consequence of the stopped coupling, using the same pinned import context as the derived-intensity child.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.zeroKillingPRMFromStoppedCouplingV3
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (life : Omega → WithTop NNReal) (term : Omega → Option ExcursionMarkV2)
    (config : Omega → Measure (NNReal × ExcursionMarkV2))
    (hConfig : Measurable config) (q : Real)
    (hSurv : ∀ s : NNReal, P {w | (s : WithTop NNReal) < life w} =
      ENNReal.ofReal (Real.exp (-q*(s : Real))))
    (n : Measure ExcursionMarkV2)
    (Q : Measure (Measure (NNReal × ExcursionMarkV2) × WithTop NNReal ×
      Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2)))
    (hQ : IsProbabilityMeasure Q)
    (hPRM : @Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8
      (Measure (NNReal × ExcursionMarkV2) × WithTop NNReal × Option ExcursionMarkV2 ×
        Measure (NNReal × ExcursionMarkV2))
      (NNReal × ExcursionMarkV2) inferInstance inferInstance Q hQ
      ((Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real)))).prod n)
      (fun z => z.1))
    (hRestrict : ∀ᵐ z ∂Q,
      z.2.2.2 = z.1.restrict
        {a : NNReal × ExcursionMarkV2 | (a.1 : WithTop NNReal) < z.2.1})
    (hMap : Measure.map (fun w => (life w, term w, config w)) P =
      Measure.map (fun z : Measure (NNReal × ExcursionMarkV2) × WithTop NNReal ×
        Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2) => z.2) Q)
    (hq : q = 0) :
    ∃ N : Omega → Measure (NNReal × ExcursionMarkV2),
      (∀ᵐ w ∂P, N w = config w) ∧
      Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 P
        ((Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real)))).prod n) N := by sorry
