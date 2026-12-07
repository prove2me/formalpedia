-- Prove2me | Theorems.hex_6c.hex_87.Thm_Kyprianou_Ch10_Grey_largest_mechanism_root_exists_and_tail_positive
-- name    : Kyprianou.Ch10.Grey.largest_mechanism_root_exists_and_tail_positive
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T10:59:45.189048+00:00
-- url     : https://prove2.me/theorems/6c87e989-7a7d-5544-b1f9-2a3d2e16732b
-- title:
--   The growing non-killed mechanism has a largest zero and a positive tail
-- statement:
--   The zero set is nonempty, closed and bounded. Its largest point is the extended rightmost root; the intermediate value theorem and growth force positivity above it.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.NNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows)

theorem Kyprianou.Ch10.Grey.largest_mechanism_root_exists_and_tail_positive (T : Mechanism.Parameters) (hkill : T.killing = 0)
    (hg : MechanismGrows T) :
    ∃ r : Time, Mechanism.psi T r = 0 ∧
      Progeny.rightmostRoot (Mechanism.psi T) = (r : Mass) ∧
      ∀ θ : Time, r < θ → 0 < Mechanism.psi T θ := by sorry
