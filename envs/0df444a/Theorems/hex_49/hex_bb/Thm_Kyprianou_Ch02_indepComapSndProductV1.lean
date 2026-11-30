-- Prove2me | Theorems.hex_49.hex_bb.Thm_Kyprianou_Ch02_indepComapSndProductV1
-- name    : Kyprianou.Ch02.indepComapSndProductV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-23T21:38:58.761611+00:00
-- url     : https://prove2.me/theorems/49bbb6c5-bd55-4079-abdb-2db6679da68b
-- title:
--   indepComapSndProductV1 : product-measure independence transfer
-- statement:
--   Product-probability independence transfer originally established as a helper in the accepted source proof of Kyprianou.Ch02.sourceFaithfulLevyItoIndependentDriversV1. The statement and its Lean proof preserve the exact source parameters and measure-space interfaces.
-- source:
--   Kyprianou (2006), Chapter 2, Theorem 2.1, proved product-driver construction

import Definitions.hex_5a.hex_63.Def_Kyprianou_Ch02_CompletedPoissonFiltration
import Mathlib
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_74.hex_2c.Def_KLSModular_LevyStochCalc_Brownian_Construction
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Definitions.hex_d0.hex_71.Def_Kyprianou_Ch02_IndependentComponents
import Definitions.hex_b1.hex_ec.Def_Kyprianou_Ch02_LargeJumpProcess
import Theorems.hex_d5.hex_2e.Thm_LevyStochCalc_Brownian_BrownianMotion_exists_readable
import Theorems.hex_1d.hex_e3.Thm_Kyprianou_poissonRandomMeasureExists

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

set_option autoImplicit false

namespace Kyprianou.Ch02
theorem indepComapSndProductV1
    {Ω₁ Ω₂ : Type*} [mΩ₁ : MeasurableSpace Ω₁] [mΩ₂ : MeasurableSpace Ω₂]
    (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁]
    (P₂ : Measure Ω₂) [IsProbabilityMeasure P₂]
    {n₁ n₂ : MeasurableSpace Ω₂} (h : Indep n₁ n₂ P₂) :
    Indep (n₁.comap (Prod.snd : Ω₁ × Ω₂ → Ω₂))
      (n₂.comap (Prod.snd : Ω₁ × Ω₂ → Ω₂)) (@Measure.prod Ω₁ Ω₂ mΩ₁ mΩ₂ P₁ P₂) := by sorry
end Kyprianou.Ch02
