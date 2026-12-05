-- Prove2me | Theorems.hex_ae.hex_af.Thm_WeilConjectures_Etale_B7_killsH_pushforward_of_domain
-- name    : WeilConjectures.Etale.B7.killsH_pushforward_of_domain
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T17:59:44.11345+00:00
-- url     : https://prove2.me/theorems/aeaf7511-0954-57f7-ba02-0ffa9ec021f5
-- title:
--   Pushforwards of finite constant sheaves along finite morphisms have the killing property
-- statement:
--   Let $A$ be a noetherian ring, $I$ an ideal and $n\in\mathbb N$. Assume `CoverKills B (IB) n M` for every finite $A$-algebra $B$ that is a domain and every finite abelian group $M$. Then for every finite morphism $\pi:Y\to\operatorname{Spec}A$ and finite abelian group $M$, the sheaf $\pi_*\underline M$ has the property `KillsH I n`.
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
open TorsionKilling
variable {A : Type u} [CommRing A] (I : Ideal A)

theorem WeilConjectures.Etale.B7.killsH_pushforward_of_domain [IsNoetherianRing A] (n : ℕ)
    (hdom : ∀ (B : Type u) [CommRing B] [IsDomain B] [Algebra A B] [Module.Finite A B]
      (M : Ab.{u + 1}) [Finite (ToType M)], CoverKills B (I.map (algebraMap A B)) n M)
    {Y : Scheme.{u}} (π : Y ⟶ Spec (CommRingCat.of A)) [IsFinite π] (M : Ab.{u + 1})
    [Finite (ToType M)] : KillsH I n ((smallEtalePushforward π).obj (const Y M)) := by sorry
