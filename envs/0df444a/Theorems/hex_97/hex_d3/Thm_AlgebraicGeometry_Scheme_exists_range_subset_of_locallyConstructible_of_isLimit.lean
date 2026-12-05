-- Prove2me | Theorems.hex_97.hex_d3.Thm_AlgebraicGeometry_Scheme_exists_range_subset_of_locallyConstructible_of_isLimit
-- name    : AlgebraicGeometry.Scheme.exists_range_subset_of_locallyConstructible_of_isLimit
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:03:22.534447+00:00
-- url     : https://prove2.me/theorems/97d3b494-33a1-5178-9dda-df082889bbc4
-- title:
--   A locally constructible set containing the image of the limit contains the image of a stage
-- statement:
--   Let $(D_i)_{i\in I}$ be a cofiltered diagram of schemes with affine transition maps and limit cone $c$ (limit $D=\lim_iD_i$), the $D_i$ quasi-compact and quasi-separated. Let $i\in I$ and $E\subseteq D_i$ locally constructible containing the image of $D\to D_i$. Then there is $g:j\to i$ such that the image of $D_j\to D_i$, and of $D_k\to D_i$ for every $k\to j$, is contained in $E$.
-- source:
--   Stacks Project, chapter Limits of Schemes (chapter PDF compiled 2026-07-14), Lemma 4.10 (tag 05F4), p. 6. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.exists_range_subset_of_locallyConstructible_of_isLimit
    {I : Type u} [Category.{u} I] [IsCofilteredOrEmpty I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ {i j} (h : i ⟶ j), IsAffineHom (D.map h)]
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    (i : I) (E : Set (D.obj i)) (hE : Topology.IsLocallyConstructible E)
    (himage : Set.range (c.π.app i) ⊆ E) :
    ∃ (j : I) (g : j ⟶ i), Set.range (D.map g) ⊆ E ∧
      ∀ (k : I) (h : k ⟶ j), Set.range (D.map (h ≫ g)) ⊆ E := by sorry
