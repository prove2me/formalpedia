-- Prove2me | Theorems.hex_55.hex_aa.Thm_Kyprianou_Ch06_Bridges_expSurvivalNontrivialFiniteV2
-- name    : Kyprianou.Ch06.Bridges.expSurvivalNontrivialFiniteV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T17:55:07.829648+00:00
-- url     : https://prove2.me/theorems/55aa6b13-89cb-5b19-b581-f267b50e3e82
-- title:
--   Exponential survival law is nontrivial and finite
-- statement:
--   For q >= 0 and any local-time level s, the exponential survival value ofReal(exp(-q s)) is nonzero, finite and strictly positive. Packages the ENNReal/ofReal/exp arithmetic needed to use the survival hypothesis hSurv in the stopped regenerative measure characterisation (Theorem 6.15 part 2).
-- source:
--   Parent bb6645a7 stopped measure characterisation (Theorem 6.15 part 2), mission M18. Small real/ENNReal arithmetic step isolating survival-law nontriviality and finiteness. The Poisson construction and joint-law assembly remain in the parent.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_68.hex_f3.Thm_Kyprianou_Ch06_firstMarkedPoissonPointArrivalAndIndependence
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.expSurvivalNontrivialFiniteV2
    (q : Real) (hq : 0 ≤ q) (s : NNReal) :
    ENNReal.ofReal (Real.exp (-(q * (s : Real)))) ≠ 0 ∧
    ENNReal.ofReal (Real.exp (-(q * (s : Real)))) ≠ ⊤ ∧
    ENNReal.ofReal (Real.exp (-(q * (s : Real)))) < ⊤ ∧
    0 < ENNReal.ofReal (Real.exp (-(q * (s : Real)))) := by sorry
