-- Prove2me | Theorems.hex_84.hex_b7.Thm_LovaszTriangleFree_g41_gauss_period_strictly_above_minus_five
-- name    : LovaszTriangleFree.g41_gauss_period_strictly_above_minus_five
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:41:38.211053+00:00
-- url     : https://prove2.me/theorems/84b7bd41-05d6-5ae8-a561-c7899494ac28
-- title:
--   G41 gauss period strictly above minus five: T2: One-line Z[t] positivity identity proving all eigenvalues of G_41 satisfy λ > -5
-- statement:
--   T2: One-line Z[t] positivity identity proving all eigenvalues of G_41 satisfy λ > -5.
--       For every integer t ≥ 0, f(-5 - t) = t^4 + 19 t^3 + 120 t^2 + 257 t + 31 > 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LovaszTriangleFree.g41_gauss_period_strictly_above_minus_five` from `src/lean/LovaszTriangleFree.lean` (`ARR-2026-4JBKA025H7830A0G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Lovasz theta(Gbar) Thresholds in Triangle-Free Graphs: Gauss-Dickson Quartic Rigidity, the Binary Weil-Kloosterman Family U(16^k), Exhaustive Circulant Mi", AIRR.SCIENCE record ARR-2026-4JBKA025H7830A0G, https://airr.science/papers/ARR-2026-4JBKA025H7830A0G/ — src/lean/LovaszTriangleFree.lean#L78-L91

import Definitions.hex_2b.hex_c5.Def_LovaszTriangleFree_830A0G

open LovaszTriangleFree LovaszTriangleFree.F4

theorem LovaszTriangleFree.g41_gauss_period_strictly_above_minus_five (t : Int) (ht : 0 ≤ t) :
    g41Poly (-5 - t) = t * t * t * t + 19 * (t * t * t) + 120 * (t * t) + 257 * t + 31 ∧
    0 < g41Poly (-5 - t) := by sorry
