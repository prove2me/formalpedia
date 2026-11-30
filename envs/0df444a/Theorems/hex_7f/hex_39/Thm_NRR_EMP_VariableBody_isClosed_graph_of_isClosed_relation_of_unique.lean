-- Prove2me | Theorems.hex_7f.hex_39.Thm_NRR_EMP_VariableBody_isClosed_graph_of_isClosed_relation_of_unique
-- name    : NRR.EMP.VariableBody.isClosed_graph_of_isClosed_relation_of_unique
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:03:58.298493+00:00
-- url     : https://prove2.me/theorems/7f396b56-6dab-53cd-9557-07a93211e5a1
-- title:
--   Variable Body: is Closed graph of is Closed relation of unique
-- statement:
--   **Uniqueness closes the graph.** If a closed relation `R` contains the graph of `f`
--   (`hf : ∀ d, R (d, f d)`) and selects each value uniquely (`huniq : ∀ d y, R (d, y) → y = f d`), then
--   the graph `{z | z.2 = f z.1}` is closed, being equal to `R`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/ClosedGraph.lean#L53-L65
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/ClosedGraph.lean#L53-L65

import Mathlib
import Definitions.hex_24.hex_85.Def_NRR_EMP_VariableBody_ClosedGraph
set_option autoImplicit true
open NRR NRR.EMP NRR.EMP.VariableBody

theorem NRR.EMP.VariableBody.isClosed_graph_of_isClosed_relation_of_unique
    {D Y : Type*} [TopologicalSpace D] [TopologicalSpace Y]
    (R : Set (D × Y)) (hR : IsClosed R)
    (f : D → Y)
    (hf : ∀ d, R (d, f d))
    (huniq : ∀ d y, R (d, y) → y = f d) :
    IsClosed {z : D × Y | z.2 = f z.1} := by sorry
