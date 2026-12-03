-- Prove2me | Theorems.hex_da.hex_a2.Thm_zeroKillingPRMFromLinkedCouplingAndPointsV8
-- name    : zeroKillingPRMFromLinkedCouplingAndPointsV8
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T07:19:55.184136+00:00
-- url     : https://prove2.me/theorems/daa29592-5bfd-5c20-b6d4-5b15c32216c3
-- title:
--   zeroKillingPRMFromLinkedCouplingAndPointsV8
-- statement:
--   Automatically extracted helper theorem zeroKillingPRMFromLinkedCouplingAndPointsV8 from oversized parent candidate c12cc597550138c96353759d025f712a7fc155040da1d1bf613e209606b0e405.
-- source:
--   candidate-decomposition:bb6645a7-4533-5be4-beda-a7c29f43bffd:c12cc597550138c96353759d025f712a7fc155040da1d1bf613e209606b0e405

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Definitions.hex_4f.hex_4c.Def_SimpleExcursionConfiguration
import Mathlib.Probability.Independence.Basic
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem zeroKillingPRMFromLinkedCouplingAndPointsV8
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (life : Omega → WithTop NNReal) (term : Omega → Option ExcursionMarkV2)
    (config : Omega → Measure (NNReal × ExcursionMarkV2))
    (hLife : Measurable life) (hTerm : Measurable term)
    (hPoints : SimpleExcursionConfiguration P life config)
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
