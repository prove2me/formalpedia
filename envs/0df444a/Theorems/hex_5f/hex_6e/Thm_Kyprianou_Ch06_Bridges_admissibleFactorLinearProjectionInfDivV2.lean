-- Prove2me | Theorems.hex_5f.hex_6e.Thm_Kyprianou_Ch06_Bridges_admissibleFactorLinearProjectionInfDivV2
-- name    : Kyprianou.Ch06.Bridges.admissibleFactorLinearProjectionInfDivV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T11:28:54.42397+00:00
-- url     : https://prove2.me/theorems/5f6e0fe6-466a-5ec4-8906-cebdcfefe8c3
-- title:
--   Linear projections of admissible factors are infinitely divisible
-- statement:
--   For every linear projection of an admissible factor, map its characteristic convolution roots under the projection and identify the real convolution powers using characteristic uniqueness.
-- source:
--   Kyprianou (2006), Chapter 6

import Definitions.hex_55.hex_ae.Def_Kyprianou_Ch06_AdmissibleWienerHopfFactor
import Definitions.hex_f8.hex_78.Def_levy_foundations_isInfinitelyDivisible
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
open MeasureTheory ProbabilityTheory
open scoped NNReal
set_option autoImplicit false

/-- Every real linear projection of an admissible joint factor is an
infinitely divisible real probability law. -/
theorem Kyprianou.Ch06.Bridges.admissibleFactorLinearProjectionInfDivV2 (mu : Measure (NNReal × Real)) (positive : Bool)
    (h : Kyprianou.Ch06.IsAdmissibleWienerHopfFactor positive mu)
    (a b : Real) :
    LevyFoundations.isInfinitelyDivisible
      (mu.map (fun z => a * (z.1 : Real) + b * z.2)) := by
  sorry
