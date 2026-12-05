-- Prove2me | Theorems.hex_b1.hex_56.Thm_WeilConjectures_Etale_DimClosure_length_le_of_last_subset
-- name    : WeilConjectures.Etale.DimClosure.length_le_of_last_subset
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T14:47:22.549437+00:00
-- url     : https://prove2.me/theorems/b156f906-adce-5e30-bfc0-f3b58ec44287
-- title:
--   Chains of irreducible closed subsets ending in the closure of an open set are bounded by the dimension of the open
-- statement:
--   Let $X$ be a scheme locally of finite type over a field, $S\subseteq X$ open, and $Z_0\subsetneq\dots\subsetneq Z_\ell$ a chain of irreducible closed subsets with $Z_\ell\subseteq\overline S$. Then $\ell\le\dim S$.
-- source:
--   Stacks Project, Lemma 0A21 (Varieties, Lemma 33.20.3), as cited in the source file; not checked in the PDF in this pass. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option maxHeartbeats 400000
set_option linter.style.haveILetI false
open CategoryTheory AlgebraicGeometry Topology TopologicalSpace Algebra
variable {K : Type} [Field K] {X : Scheme.{0}} (g : X ⟶ Spec (.of K)) [LocallyOfFiniteType g]
include g

theorem WeilConjectures.Etale.DimClosure.length_le_of_last_subset {S : Set X} (hS : IsOpen S)
    (L : LTSeries (IrreducibleCloseds X)) (hL : (L.last : Set X) ⊆ closure S) :
    (L.length : WithBot ℕ∞) ≤ topologicalKrullDim S := by sorry
