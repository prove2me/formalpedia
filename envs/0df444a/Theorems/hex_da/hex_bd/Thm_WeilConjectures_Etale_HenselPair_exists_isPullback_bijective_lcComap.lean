-- Prove2me | Theorems.hex_da.hex_bd.Thm_WeilConjectures_Etale_HenselPair_exists_isPullback_bijective_lcComap
-- name    : WeilConjectures.Etale.HenselPair.exists_isPullback_bijective_lcComap
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T06:57:20.174938+00:00
-- url     : https://prove2.me/theorems/dabdb93c-15f1-55e3-998b-25991e2d0693
-- title:
--   Locally constant functions on a finite scheme over a henselian pair and on its closed fibre
-- statement:
--   Let $(A,I)$ be a henselian pair, $\pi:X'\to\operatorname{Spec}A$ finite and $N$ a type. There is a cartesian square $Z'=X'\times_{\operatorname{Spec}A}\operatorname{Spec}A/I$ with projection $g':Z'\to X'$ such that pulling back locally constant $N$-valued functions along $g'$ is bijective.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 11.6 (tag 09XI): characterizations of henselian pairs (lifting along étale maps, idempotents of finite and integral algebras, Gabber's criterion), p. 30. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e0.hex_5d.Def_WeilConjectures_Etale_HenselianLocallyConstantSections

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.HenselPair
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
universe u v
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
variable {A : Type u} [CommRing A] (I : Ideal A) (M : Ab.{u + 1})

theorem WeilConjectures.Etale.HenselPair.exists_isPullback_bijective_lcComap [HenselianRing A I] {X' : Scheme.{u}}
    (π : X' ⟶ Spec (CommRingCat.of A)) [IsFinite π] (N : Type v) :
    ∃ (Z' : Scheme.{u}) (g' : Z' ⟶ X') (f' : Z' ⟶ Spec (CommRingCat.of (A ⧸ I))),
      IsPullback g' f' π (specMk I) ∧ Function.Bijective (lcComap N g') := by sorry
