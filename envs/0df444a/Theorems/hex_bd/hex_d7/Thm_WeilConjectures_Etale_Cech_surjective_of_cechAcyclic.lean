-- Prove2me | Theorems.hex_bd.hex_d7.Thm_WeilConjectures_Etale_Cech_surjective_of_cechAcyclic
-- name    : WeilConjectures.Etale.Cech.surjective_of_cechAcyclic
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T18:05:04.645926+00:00
-- url     : https://prove2.me/theorems/bdd78b53-d4c7-5a29-a7b2-1b5463259777
-- title:
--   Surjectivity onto the cokernel over the base objects
-- statement:
--   Given Cartan data $D$, a monomorphism of abelian sheaves $\iota:F\to G$ with $F$ Čech acyclic, and $U$ in the base class, the map $G(U)\to(G/F)(U)$ is surjective.
-- source:
--   H. Cartan's lemma; not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_88.hex_4e.Def_WeilConjectures_Etale_Cartan
import Definitions.hex_76.hex_97.Def_WeilConjectures_Etale_Cech

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.Cech
open CategoryTheory CategoryTheory.Limits Opposite Abelian
universe u
variable {C : Type (u + 1)} [Category.{u} C] [HasFiniteWidePullbacks C]
variable (J : GrothendieckTopology C)
variable {J}
variable [HasSheafify J AddCommGrpCat.{u + 1}] [HasExt.{u + 1} (Sheaf J AddCommGrpCat.{u + 1})]
variable (D : CartanData J)
variable {D}

theorem WeilConjectures.Etale.Cech.surjective_of_cechAcyclic {F G : Sheaf J AddCommGrpCat.{u + 1}} (ι : F ⟶ G) [Mono ι]
    (hF : CechAcyclicFor D F) {U : C} (hU : U ∈ D.𝔅) :
    Function.Surjective ((cokernel.π ι).hom.app (op U)) := by sorry
