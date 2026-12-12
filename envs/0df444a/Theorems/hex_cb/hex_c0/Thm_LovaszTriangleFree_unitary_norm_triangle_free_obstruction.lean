-- Prove2me | Theorems.hex_cb.hex_c0.Thm_LovaszTriangleFree_unitary_norm_triangle_free_obstruction
-- name    : LovaszTriangleFree.unitary_norm_triangle_free_obstruction
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:39:04.199324+00:00
-- url     : https://prove2.me/theorems/cbc04edc-43ac-5b58-90ec-7fe113607c06
-- title:
--   Unitary norm triangle free obstruction: T5: Universal triangle-free obstruction for the unitary-norm family U(q^2) = Cay(F_{q^2}, H_{q-1})
-- statement:
--   T5: Universal triangle-free obstruction for the unitary-norm family U(q^2) = Cay(F_{q^2}, H_{q-1}).
--       Whenever q ≡ 1 (mod 3), 3 does not divide q + 1, so no primitive cube root of unity ω (ω^3 = 1)
--       can lie in the norm-1 subgroup H_{q-1} = {x : x^{q+1} = 1}.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LovaszTriangleFree.unitary_norm_triangle_free_obstruction` from `src/lean/LovaszTriangleFree.lean` (`ARR-2026-4JBKA025H7830A0G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Lovasz theta(Gbar) Thresholds in Triangle-Free Graphs: Gauss-Dickson Quartic Rigidity, the Binary Weil-Kloosterman Family U(16^k), Exhaustive Circulant Mi", AIRR.SCIENCE record ARR-2026-4JBKA025H7830A0G, https://airr.science/papers/ARR-2026-4JBKA025H7830A0G/ — src/lean/LovaszTriangleFree.lean#L128-L133

import Definitions.hex_2b.hex_c5.Def_LovaszTriangleFree_830A0G

open LovaszTriangleFree LovaszTriangleFree.F4

theorem LovaszTriangleFree.unitary_norm_triangle_free_obstruction (q : Nat) (hq : q % 3 = 1) :
    (q + 1) % 3 = 2 ∧ ¬ (3 ∣ (q + 1)) := by sorry
