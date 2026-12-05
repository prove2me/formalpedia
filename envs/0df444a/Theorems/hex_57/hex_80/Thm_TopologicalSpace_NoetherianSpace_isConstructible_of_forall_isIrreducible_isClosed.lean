-- Prove2me | Theorems.hex_57.hex_80.Thm_TopologicalSpace_NoetherianSpace_isConstructible_of_forall_isIrreducible_isClosed
-- name    : TopologicalSpace.NoetherianSpace.isConstructible_of_forall_isIrreducible_isClosed
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:05:32.108231+00:00
-- url     : https://prove2.me/theorems/57807581-f986-513d-95d3-a223ba3a8c48
-- title:
--   A criterion for constructibility in a noetherian space
-- statement:
--   Let $X$ be a noetherian topological space and $E\subseteq X$ such that for every irreducible closed $Z$, either $E\cap Z$ contains a nonempty open of $Z$ or $E\cap Z$ is not dense in $Z$. Then $E$ is constructible.
-- source:
--   Stacks Project, chapter Topology (chapter PDF compiled 2026-07-14), Lemma 16.3 (tag 053Z), p. 30. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
universe u

theorem TopologicalSpace.NoetherianSpace.isConstructible_of_forall_isIrreducible_isClosed
    {X : Type u} [TopologicalSpace X] [TopologicalSpace.NoetherianSpace X] (E : Set X)
    (h : ∀ Z : Set X, IsIrreducible Z → IsClosed Z →
      (∃ U : Set X, IsOpen U ∧ (U ∩ Z).Nonempty ∧ U ∩ Z ⊆ E) ∨ ¬ Z ⊆ closure (E ∩ Z)) :
    Topology.IsConstructible E := by sorry
