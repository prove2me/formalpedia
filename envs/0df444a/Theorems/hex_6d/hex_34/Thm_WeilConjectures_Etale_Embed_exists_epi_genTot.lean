-- Prove2me | Theorems.hex_6d.hex_34.Thm_WeilConjectures_Etale_Embed_exists_epi_genTot
-- name    : WeilConjectures.Etale.Embed.exists_epi_genTot
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T14:20:02.294295+00:00
-- url     : https://prove2.me/theorems/6d345391-08a2-5e2f-a63c-2122dd343bb7
-- title:
--   A constructible torsion sheaf on a noetherian affine scheme is a quotient of finitely many generators
-- statement:
--   For a noetherian ring $A$ and a constructible torsion abelian sheaf $G$ on $(\operatorname{Spec}A)_{ét}$, there is a finite set $S$ of generating sections such that the induced morphism from the corresponding finite sum of sheaves $\mathbb Z/N_a[V_a]$ onto $G$ is an epimorphism.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 82.1 (tag 09ZE): on an affine scheme, a class of positive degree on a closed subscheme is killed by an injection of torsion sheaves, p. 148. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_3f.hex_94.Def_WeilConjectures_Etale_TorsionPresentationDiagram

open WeilConjectures WeilConjectures.Etale
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale.TorsionColim
open scoped ZeroObject
universe u
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme.{u}}

theorem WeilConjectures.Etale.Embed.exists_epi_genTot {A : Type u} [CommRing A] [IsNoetherianRing A]
    {G : SmallEtaleAbelianSheaf (Spec (CommRingCat.of A))} (hG : IsConstructibleTorsion G) :
    ∃ S : Finset (Gen G), Epi (genTot S) := by sorry
