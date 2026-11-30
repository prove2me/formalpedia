-- Prove2me | Theorems.hex_d3.hex_42.Thm_Kyprianou_Ch06_WorkerC1_strictContactInfimumFromWeakRationalInfima
-- name    : Kyprianou.Ch06.WorkerC1.strictContactInfimumFromWeakRationalInfima
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T23:46:12.900632+00:00
-- url     : https://prove2.me/theorems/d342fe0b-68a6-59b1-b2e7-5a6b92e34562
-- title:
--   Strict first contact as an infimum of rational weak first contacts
-- statement:
--   For an arbitrary set of nonnegative times and an extended starting threshold, the first time strictly exceeding the threshold is the infimum of the first weak contacts at nonnegative rational delays exceeding that threshold. The empty contact set has infimum infinity.
-- source:
--   Kyprianou (2006), Theorem 6.7; Kingman/Bertoin regenerative-set normalised delayed contact construction.

import Mathlib.Data.NNReal.Defs
open Set
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.strictContactInfimumFromWeakRationalInfima
    (C : Set NNReal) (a : WithTop NNReal) :
    sInf ((fun r : NNReal => (r : WithTop NNReal)) '' {r | a < (r : WithTop NNReal) ∧ r ∈ C}) =
    ⨅ q : ℚ≥0, if a < ((q : NNReal) : WithTop NNReal) then
      sInf ((fun r : NNReal => (r : WithTop NNReal)) '' {r | (q : NNReal) ≤ r ∧ r ∈ C})
      else ⊤ := by
  sorry
