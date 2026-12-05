-- Prove2me | Theorems.hex_97.hex_14.Thm_TopologicalSpace_NoetherianSpace_mem_nhds_of_isConstructible_of_forall_isIrreducible
-- name    : TopologicalSpace.NoetherianSpace.mem_nhds_of_isConstructible_of_forall_isIrreducible
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:05:32.725405+00:00
-- url     : https://prove2.me/theorems/9714c730-d0b4-588d-a4d0-fa6d638bde7f
-- title:
--   When a constructible set is a neighbourhood
-- statement:
--   Let $X$ be a noetherian topological space, $E$ constructible and $x\in X$. If $E\cap Y$ is dense in $Y$ for every irreducible closed $Y\ni x$, then $E$ is a neighbourhood of $x$.
-- source:
--   Stacks Project, chapter Topology (chapter PDF compiled 2026-07-14), Lemma 16.4 (tag 0540), p. 31. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
universe u

theorem TopologicalSpace.NoetherianSpace.mem_nhds_of_isConstructible_of_forall_isIrreducible
    {X : Type u} [TopologicalSpace X] [TopologicalSpace.NoetherianSpace X] {E : Set X}
    (hE : Topology.IsConstructible E) (x : X)
    (h : ∀ Y : Set X, IsIrreducible Y → IsClosed Y → x ∈ Y → Y ⊆ closure (E ∩ Y)) :
    E ∈ nhds x := by sorry
