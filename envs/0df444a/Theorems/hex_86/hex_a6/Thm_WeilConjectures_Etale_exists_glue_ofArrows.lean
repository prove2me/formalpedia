-- Prove2me | Theorems.hex_86.hex_a6.Thm_WeilConjectures_Etale_exists_glue_ofArrows
-- name    : WeilConjectures.Etale.exists_glue_ofArrows
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T15:14:24.991165+00:00
-- url     : https://prove2.me/theorems/86a6cc34-7aa9-50cb-a4ad-159e059fe673
-- title:
--   Gluing sections over a finite disjoint open cover
-- statement:
--   Let $G$ be an abelian sheaf on $Y_{ét}$ and $(e_i:P_i\to U)$ a family of morphisms of étale $Y$-schemes whose underlying morphisms are monomorphisms with pairwise disjoint images covering $U$. Then every family of sections $\tau_i\in G(P_i)$ is the restriction of a section $\sigma\in G(U)$.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale
universe u
set_option backward.isDefEq.respectTransparency.types false
variable {X Y : Scheme.{u}} (f : Y ⟶ X) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (s : Spec (.of Ω) ⟶ X)
variable {f s} [IsFinite f]

theorem WeilConjectures.Etale.exists_glue_ofArrows (G : SmallEtaleAbelianSheaf Y) {U : Y.Etale} {ι : Type*}
    {P : ι → Y.Etale} (e : ∀ i, P i ⟶ U) (hcov : ⋃ i, Set.range (e i).left = Set.univ)
    (hdisj : ∀ i j, i ≠ j → Disjoint (Set.range (e i).left) (Set.range (e j).left))
    (hmono : ∀ i, Mono (e i).left) (τ : ∀ i, ToType (G.obj.obj (op (P i)))) :
    ∃ σ : ToType (G.obj.obj (op U)), ∀ i, G.obj.map (e i).op σ = τ i := by sorry
