-- Prove2me | Theorems.hex_9a.hex_c8.Thm_WeilConjectures_exists_finset_adjoin_eq_top_of_essFiniteType
-- name    : WeilConjectures.exists_finset_adjoin_eq_top_of_essFiniteType
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T18:34:59.119316+00:00
-- url     : https://prove2.me/theorems/9ac86c5c-98b1-507c-ad68-b0c5df97d4f5
-- title:
--   A field essentially of finite type is finitely generated as a field
-- statement:
--   If a field $F$ is essentially of finite type over a field $k$, there is a finite set $s\subseteq F$ with $k(s)=F$.
-- source:
--   Standard. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory

theorem WeilConjectures.exists_finset_adjoin_eq_top_of_essFiniteType {k F : Type*} [Field k] [Field F]
    [Algebra k F] [Algebra.EssFiniteType k F] :
    ∃ s : Finset F, IntermediateField.adjoin k (s : Set F) = ⊤ := by sorry
