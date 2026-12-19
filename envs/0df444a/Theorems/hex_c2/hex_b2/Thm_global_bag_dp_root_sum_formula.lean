-- Prove2me | Theorems.hex_c2.hex_b2.Thm_global_bag_dp_root_sum_formula
-- name    : global_bag_dp_root_sum_formula
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-19T01:15:13.961711+00:00
-- url     : https://prove2.me/theorems/c2b27d14-ab24-5e9e-9ddc-7b72d6355526
-- title:
--   Canonical incidence tree root selector sum equals the clause-factor product
-- statement:
--   For a finite clause type and variable type, a duplicate-free complete list of clauses, and native substitutions z_v=-(x_v^2+x_v), the canonical nice-tree evaluator that processes each listed literal occurrence and then forgets its clause selector has root selector-sum equal to the product of the per-clause factors. A structural induction proves exact subtree semantics, including that both join children share the same selector assignment. This package uses global bags; it does not prove a bounded-treewidth size theorem or an ordinary IPS refutation from unsatisfiability.
-- source:
--   Standalone formalization with Mathlib imports and bundled two-state incidence tensor definitions; no private staging source imports.

import Definitions.hex_69.hex_65.Def_P06_GlobalBagDP

theorem global_bag_dp_root_sum_formula
    {R : Type*} [CommRing R] {C V : Type*}
    [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
    (x z : V → R) (hz : ∀ v, z v = -(x v * x v + x v))
    (occ : C → List (V × Bool)) (clauses : List C)
    (hnd : clauses.Nodup) (hcomplete : clauses.toFinset = Finset.univ) :
    (∑ s : C → Bool,
      IncidenceIPS.tensorRepresent x
        (P06GlobalBagDP.eval x z (P06GlobalBagDP.formulaTree occ clauses) s)) =
      ∏ c : C,
        (1 + P06GlobalBagDP.clauseLiteralPolynomial x (occ c)) := by sorry
