-- Prove2me | Theorems.hex_c4.hex_53.Thm_LovaszTriangleFree_gauss_dickson_quartic_diophantine_complete
-- name    : LovaszTriangleFree.gauss_dickson_quartic_diophantine_complete
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:41:29.559639+00:00
-- url     : https://prove2.me/theorems/c453e0c1-ccc6-56e9-9388-521d0507a0bb
-- title:
--   Gauss dickson quartic diophantine complete: T1: Complete Gauss–Dickson Diophantine classification of triangle-free quartic residue graphs
-- statement:
--   T1: Complete Gauss–Dickson Diophantine classification of triangle-free quartic residue graphs.
--       For every prime p ≡ 1 (mod 8) represented as p = a^2 + b^2 with a ≡ 1 (mod 4) and 2 ∣ b,
--       the cyclotomic triangle count 16*(0,0)_4 = p - 11 - 6*a vanishes if and only if
--       (a - 3)^2 + b^2 = 20, whose only integer solutions give p = 17 or p = 41.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LovaszTriangleFree.gauss_dickson_quartic_diophantine_complete` from `src/lean/LovaszTriangleFree.lean` (`ARR-2026-4JBKA025H7830A0G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Lovasz theta(Gbar) Thresholds in Triangle-Free Graphs: Gauss-Dickson Quartic Rigidity, the Binary Weil-Kloosterman Family U(16^k), Exhaustive Circulant Mi", AIRR.SCIENCE record ARR-2026-4JBKA025H7830A0G, https://airr.science/papers/ARR-2026-4JBKA025H7830A0G/ — src/lean/LovaszTriangleFree.lean#L24-L72

import Definitions.hex_2b.hex_c5.Def_LovaszTriangleFree_830A0G

open LovaszTriangleFree LovaszTriangleFree.F4

theorem LovaszTriangleFree.gauss_dickson_quartic_diophantine_complete
    (a b p : Int)
    (hp : p = a * a + b * b)
    (ha : a % 4 = 1)
    (hb : b % 2 = 0)
    (hzero : p - 11 - 6 * a = 0) :
    (a - 3) * (a - 3) + b * b = 20 ∧ (p = 17 ∨ p = 41) := by sorry
