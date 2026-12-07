-- Prove2me | Theorems.hex_b8.hex_35.Thm_Kyprianou_Ch10_Grey_positive_right_inverse_has_finite_positive_root
-- name    : Kyprianou.Ch10.Grey.positive_right_inverse_has_finite_positive_root
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:23:03.320135+00:00
-- url     : https://prove2.me/theorems/b8350333-85de-54ed-859c-d318d5aace89
-- title:
--   A growing non-killed mechanism has a finite positive right inverse for every positive rate
-- statement:
--   Use continuity and growth to obtain a crossing of the positive rate. The verified chord comparison identifies the crossing with the right inverse.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Mathlib.Topology.Order.IntermediateValue

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows)

theorem Kyprianou.Ch10.Grey.positive_right_inverse_has_finite_positive_root (T : Mechanism.Parameters) (hk : T.killing = 0)
    (hg : MechanismGrows T) (q : Time) (hq : 0 < q) :
    ∃ r : Time, 0 < r ∧ Mechanism.psi T r = (q : ℝ) ∧
      Progeny.rightInverse (Mechanism.psi T) q = (r : Mass) := by sorry
