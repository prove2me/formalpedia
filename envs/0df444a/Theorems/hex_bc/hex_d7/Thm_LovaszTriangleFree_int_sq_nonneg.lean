-- Prove2me | Theorems.hex_bc.hex_d7.Thm_LovaszTriangleFree_int_sq_nonneg
-- name    : LovaszTriangleFree.int_sq_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:38:46.764724+00:00
-- url     : https://prove2.me/theorems/bcd7eba2-d0aa-5ef8-b4de-65f6a6c37909
-- title:
--   Int sq nonneg (ARR-2026-4JBKA025H7830A0G)
-- statement:
--   Formalized theorem `LovaszTriangleFree.int_sq_nonneg` from **Exact Lovasz theta(Gbar) Thresholds in Triangle-Free Graphs: Gauss-Dickson Quartic Rigidity, the Binary Weil-Kloosterman Family U(16^k), Exhaustive Circulant Minimality at n=40, and a Certified 36-Vertex Record** (`ARR-2026-4JBKA025H7830A0G`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/LovaszTriangleFree.lean` (`ARR-2026-4JBKA025H7830A0G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Lovasz theta(Gbar) Thresholds in Triangle-Free Graphs: Gauss-Dickson Quartic Rigidity, the Binary Weil-Kloosterman Family U(16^k), Exhaustive Circulant Mi", AIRR.SCIENCE record ARR-2026-4JBKA025H7830A0G, https://airr.science/papers/ARR-2026-4JBKA025H7830A0G/ — src/lean/LovaszTriangleFree.lean#L14-L20

import Definitions.hex_2b.hex_c5.Def_LovaszTriangleFree_830A0G

open LovaszTriangleFree LovaszTriangleFree.F4

theorem LovaszTriangleFree.int_sq_nonneg (x : Int) : 0 ≤ x * x := by sorry
