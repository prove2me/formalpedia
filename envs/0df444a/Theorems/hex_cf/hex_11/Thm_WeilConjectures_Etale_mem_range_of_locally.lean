-- Prove2me | Theorems.hex_cf.hex_11.Thm_WeilConjectures_Etale_mem_range_of_locally
-- name    : WeilConjectures.Etale.mem_range_of_locally
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T15:14:27.678515+00:00
-- url     : https://prove2.me/theorems/cf11a71b-96a1-5170-a997-a0a474ae0191
-- title:
--   A section locally in the image of an injective map is in the image
-- statement:
--   Let $\iota:F\to G$ be a morphism of abelian sheaves on a site injective on sections, and $s\in G(V)$. If $s$ restricted along each arrow of a covering sieve of $V$ lies in the image of $\iota$, then $s$ lies in the image of $\iota$.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory CategoryTheory.Limits Opposite
universe u
variable {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}

theorem WeilConjectures.Etale.mem_range_of_locally {F G : Sheaf J AddCommGrpCat.{u + 1}} (ι : F ⟶ G)
    (hinj : ∀ Y, Function.Injective (ι.hom.app (op Y))) {V : C} (S : Sieve V) (hS : S ∈ J V)
    (s : ToType (G.obj.obj (op V)))
    (h : ∀ ⦃Y : C⦄ (f : Y ⟶ V), S f → ∃ t, ι.hom.app (op Y) t = G.obj.map f.op s) :
    ∃ t, ι.hom.app (op V) t = s := by sorry
