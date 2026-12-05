-- Prove2me | Theorems.hex_a9.hex_28.Thm_WeilConjectures_Etale_B7_killsH_pushforward_spec_of_cover
-- name    : WeilConjectures.Etale.B7.killsH_pushforward_spec_of_cover
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T15:10:48.906858+00:00
-- url     : https://prove2.me/theorems/a92828b7-4997-5fa8-8720-dbcd247c7cb0
-- title:
--   The killing property for a pushforward from an affine finite cover
-- statement:
--   Let $A\to B$ be a finite ring map, $I\subseteq A$ an ideal, $Y\cong\operatorname{Spec}B$ and $M$ a finite abelian group. If `CoverKills B (IB) n M` holds, then the pushforward of the constant sheaf $\underline M$ along $Y\cong\operatorname{Spec}B\to\operatorname{Spec}A$ has the property `KillsH I n`.
--
--   **Formalization Note.** The statement file carries a local limit `set_option maxHeartbeats 1600000`.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 82.1 (tag 09ZE): on an affine scheme, a class of positive degree on a closed subscheme is killed by an injection of torsion sheaves, p. 148. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_55.hex_46.Def_WeilConjectures_Etale_TorsionClassKilling

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.B7
open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale TensorProduct
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
universe u
variable {A : Type u} [CommRing A] (I : Ideal A)
set_option maxHeartbeats 1600000

theorem WeilConjectures.Etale.B7.killsH_pushforward_spec_of_cover (n : ℕ) {B : Type u} [CommRing B] [Algebra A B]
    [Module.Finite A B] {Y : Scheme.{u}} (e : Y ≅ Torsor.SpecR B) (M : Ab.{u + 1})
    [Finite (ToType M)] (hcov : CoverKills B (I.map (algebraMap A B)) n M) :
    KillsH I n ((smallEtalePushforward (e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap A B)))).obj
      (const Y M)) := by sorry
