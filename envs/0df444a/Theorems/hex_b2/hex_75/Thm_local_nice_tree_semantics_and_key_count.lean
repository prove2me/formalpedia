-- Prove2me | Theorems.hex_b2.hex_75.Thm_local_nice_tree_semantics_and_key_count
-- name    : local_nice_tree_semantics_and_key_count
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-19T02:36:32.490138+00:00
-- url     : https://prove2.me/theorems/b27554d4-4b1d-59a3-9945-33162d845897
-- title:
--   Local-bag tree semantics and exact live-key count
-- statement:
--   For every finite local-bag nice tree and every selector assignment, the tensor table evaluates to the ordinary polynomial recurrence for that subtree. Introduced incidence edges contribute their literal factors; clause forgetting sums the two choices of the now-dead selector; variable forgetting uses the published true-slot elimination bridge; joins multiply tensors at the same selector assignment, enforcing shared clause choices. The finite set of selector and variable assignments false outside the respective bags has exactly 2^(|Bv|+|Bc|) keys. This does not prove a table-support invariant, a bounded-cost runtime theorem, a root clause-product identity, or an ordinary IPS refutation for unsatisfiable formulas.
-- source:
--   Self-contained local-tree/evaluator definition and structural induction, importing the public incidence tensor algebra definition; no private staging-source imports.

import Definitions.hex_96.hex_f5.Def_P06_LocalBagDP

theorem local_nice_tree_semantics_and_key_count
    {R : Type*} [CommRing R] {C V : Type*}
    [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
    (x z : V → R) (hz : ∀ v, z v = -(x v * x v + x v))
    {Bv : Finset V} {Bc : Finset C}
    (t : P06LocalBagDP.LocalTree C V Bv Bc) :
    (∀ s, IncidenceIPS.tensorRepresent x
      (P06LocalBagDP.eval x z t s) = P06LocalBagDP.ordinaryMeaning x t s) ∧
      Fintype.card (P06LocalBagDP.SupportedKeys Bv Bc) =
        2 ^ (Bv.card + Bc.card) := by sorry
