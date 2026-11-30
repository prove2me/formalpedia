-- Prove2me | Theorems.hex_53.hex_81.Thm_NUS_bounded_radius_contraction
-- name    : NUS.bounded_radius_contraction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T22:33:16.188202+00:00
-- url     : https://prove2.me/theorems/538133bd-0d88-572b-835d-283f85d34e29
-- title:
--   NUS: bounded radius contraction
-- statement:
--   **Lemma 3.2 (Bounded-radius contraction).**  Let `G` be a graph on live vertices
--   `V` plus a root `none`, in which at most `f` live vertices are isolated (incident with
--   neither a live edge nor a root edge).  Then `G` contains a forest `F` such that
--   components of `F` avoiding the root have diameter at most `3`; every live vertex in the
--   root's component is at distance at most `4` from the root; and the number of components
--   avoiding the root — the retained live blocks — is at most `(N + f)/2`.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Contraction.lean#L97-L688
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Contraction.lean#L97-L688

import Mathlib
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
set_option autoImplicit false
open NUS
open SimpleGraph

theorem NUS.bounded_radius_contraction {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph (Option V)) [DecidableRel G.Adj] (f : ℕ)
    (hf : (Finset.univ.filter fun v : V => ∀ w, ¬G.Adj (some v) w).card ≤ f) :
    ∃ F : SimpleGraph (Option V), F ≤ G ∧ F.IsAcyclic ∧
      (∀ u v : Option V, F.Reachable u v → ¬F.Reachable u none → F.dist u v ≤ 3) ∧
      (∀ v : V, F.Reachable (some v) none → F.dist (some v) none ≤ 4) ∧
      2 * Nat.card {c : F.ConnectedComponent // (none : Option V) ∉ c.supp} ≤
        Fintype.card V + f ∧
      ∃ (parent : Option V → Option (Option V)) (rk : Option V → ℕ),
        (∀ x y, F.Adj x y ↔
          x ≠ y ∧ (parent x = some y ∨ parent y = some x)) ∧
        (∀ x y, parent x = some y → rk y < rk x) ∧
        (∀ v : V, rk (some v) ≤ 3) ∧
        2 * (Finset.univ.filter fun v : V => parent (some v) = none).card ≤
          Fintype.card V + f := by sorry
