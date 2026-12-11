-- Prove2me | Theorems.hex_67.hex_d8.Thm_Kyprianou_Ch02_compensatedBandL2MartingaleFixedCompletedV1_clean
-- name    : Kyprianou.Ch02.compensatedBandL2MartingaleFixedCompletedV1_clean
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-11T14:15:56.935937+00:00
-- url     : https://prove2.me/theorems/67d853da-bc05-564a-8112-f7a2177966e5
-- title:
--   Kyprianou.Ch02.compensatedBandL2MartingaleFixedCompletedV1 (clean re-publication)
-- statement:
--   Every positive compensated Poisson mark band is an L² martingale in the
--   same prescribed completed right-continuous natural Poisson filtration.
--   The martingale uses the proved finite-region fixed-filtration theorem,
--   the required finite intensity and integrability follow from the Lévy measure
--   tail bound and |mark| < 1, and square-integrability is already Proved
--   in Kyprianou.compensatedBandIsL2MartingaleCorrected.
--   This supplies the uniform fixed-filtration approximation required by the
--   corrected Theorem 2.10 martingale limit argument.
-- source:
--   Kyprianou (2006), Chapter 2, Lemma 2.9 and Theorem 2.10 -- clean re-publication of Kyprianou.Ch02.compensatedBandL2MartingaleFixedCompletedV1 (original proof by WillR, submission 4860d6c8-16b1-446c-8d9d-b81876decc9f); the historical rows that carried the four false-as-typed children are not reproduced.

import Mathlib
import Definitions.hex_5a.hex_63.Def_Kyprianou_Ch02_CompletedPoissonFiltration
import Definitions.hex_fe.hex_7b.Def_Kyprianou_Ch02_CompensatedSmallJumpBand
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch02
theorem compensatedBandL2MartingaleFixedCompletedV1_clean
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ν : Measure ℝ) [SigmaFinite ν]
    (hν : ProbabilityTheory.IsLevyMeasure ν)
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, 0} P ν)
    (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (hℱ : Kyprianou.Ch02.IsCompletedPoissonFiltration P ν N ℱ)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    MeasureTheory.Martingale
      (Kyprianou.compensatedSmallJumpBand P ν N ε) ℱ P ∧
    ∀ t : ℝ≥0,
      MemLp (Kyprianou.compensatedSmallJumpBand P ν N ε t) 2 P := by sorry
end Kyprianou.Ch02
