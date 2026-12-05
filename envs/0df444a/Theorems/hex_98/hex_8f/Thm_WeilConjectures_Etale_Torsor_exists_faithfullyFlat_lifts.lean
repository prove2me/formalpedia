-- Prove2me | Theorems.hex_98.hex_8f.Thm_WeilConjectures_Etale_Torsor_exists_faithfullyFlat_lifts
-- name    : WeilConjectures.Etale.Torsor.exists_faithfullyFlat_lifts
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T05:09:55.119183+00:00
-- url     : https://prove2.me/theorems/988fe849-6919-5ddc-b62d-a9274ec4b28b
-- title:
--   A torsor class lifts after a faithfully flat étale extension
-- statement:
--   Let $Z\cong\operatorname{Spec}R$ (universe $u$), $\iota$ a finite abelian group and $s$ a global section of the cokernel in the torsor sequence $0\to\mathcal{LC}_\iota\to I\to I/\mathcal{LC}_\iota\to0$ of an injective hull. There is a faithfully flat étale $R$-algebra $S$ and a section of $I$ over $\operatorname{Spec}S$ lifting $s$.
-- source:
--   Stacks Project, chapter Cohomology on Sites (chapter PDF compiled 2026-07-14), Lemma 4.3 (tag 03AJ): isomorphism classes of $H$-torsors correspond to $H^1(\mathcal C,H)$, p. 4. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_43.hex_53.Def_WeilConjectures_Etale_TorsorRepr

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.Torsor
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
universe u
variable {R : Type u} [CommRing R] {Z : Scheme.{u}} (θ : Z ≅ SpecR R)
variable {ι : Type u} [AddCommGroup ι] [Fintype ι] [DecidableEq ι]

theorem WeilConjectures.Etale.Torsor.exists_faithfullyFlat_lifts
    (s : ToType ((Sq (X := Z) (coef ι)).X₃.obj.obj (op (topEtale Z)))) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S) (_ : Algebra.Etale R S)
      (_ : Module.FaithfullyFlat R S)
      (x : ToType ((Sq (X := Z) (coef ι)).X₂.obj.obj (op (obj θ S)))), Lifts s x := by sorry
