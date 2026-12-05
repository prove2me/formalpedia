-- Prove2me | Theorems.hex_cf.hex_2a.Thm_WeilConjectures_Etale_Embed_exists_point_embedding
-- name    : WeilConjectures.Etale.Embed.exists_point_embedding
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T14:20:04.402891+00:00
-- url     : https://prove2.me/theorems/cf2ad7c5-7366-5195-81d3-73de95d589b7
-- title:
--   A constructible torsion sheaf on a noetherian affine scheme maps to a finite pushforward injectively at a point
-- statement:
--   For a noetherian ring $A$, a constructible torsion abelian sheaf $G$ on $(\operatorname{Spec}A)_{ét}$ and a point $x$, there are a finite morphism $f:Y\to\operatorname{Spec}A$, an abelian group $M$ and $\chi:G\to f_*\underline M$ injective on the stalks at all geometric points over $x$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 74.3 (tag 09Z6): on a Noetherian scheme every constructible abelian sheaf injects into a finite product of $f_{i*}\underline{M_i}$ with $f_i$ finite and $M_i$ finite, p. 129. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_21.hex_f1.Def_FiniteFields_Etale_ConstructibleSerreComplement
import Definitions.hex_d1.hex_4d.Def_WeilConjectures_Etale_StalkwiseInjectivity

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.Embed
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

universe u
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
variable {A : Type u} [CommRing A]
local notation "𝕏" => Spec (CommRingCat.of A)

theorem WeilConjectures.Etale.Embed.exists_point_embedding [IsNoetherianRing A] {G : SmallEtaleAbelianSheaf 𝕏}
    (hG : IsConstructibleTorsion G) (x : 𝕏) :
    ∃ (d : HenselPair.FinitePushforwardDatum A) (χ : G ⟶ d.sheaf), InjOver χ x := by sorry
