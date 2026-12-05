-- Prove2me | Theorems.hex_73.hex_c0.Thm_WeilConjectures_P1Proper_TorsorClass_exists_lifts_descAlg_prime
-- name    : WeilConjectures.P1Proper.TorsorClass.exists_lifts_descAlg_prime
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T14:21:32.14367+00:00
-- url     : https://prove2.me/theorems/73c0b789-9f7e-58a9-b723-6ff236d5421b
-- title:
--   The tautological section on the descended algebra
-- statement:
--   Let $Z\cong\operatorname{Spec}R$, $\iota$ a finite abelian group, $0\to\underline\iota\to I\to Q\to0$ the sequence with injective middle term, $s\in Q(Z)$, $S$ a faithfully flat étale $R$-algebra and $x\in I(\operatorname{Spec}S)$ lifting $s$, with descended algebra $C$. There is $z\in I(\operatorname{Spec}C)$ lifting $s$ whose pullback to $S\otimes_RC$ is the pullback of $x$ plus the tautological locally constant function.
-- source:
--   Stacks Project, chapter Descent (chapter PDF compiled 2026-07-14), Proposition 3.9 (tag 023N), p. 8. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 64.4 (tag 03RV), p. 101. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1e.hex_d0.Def_WeilConjectures_P1Proper_TorsorClassAffine

open WeilConjectures WeilConjectures.P1Proper
open WeilConjectures.P1Proper.TorsorClass
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Abelian FiniteFields.Etale TensorProduct
open Torsor0A5G WeilConjectures.Etale WeilConjectures.Etale.Torsor WeilConjectures.Etale.LocConstU
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
universe u
variable {R : Type u} [CommRing R] {ι : Type u} [AddCommGroup ι] [Fintype ι] [DecidableEq ι]
  {Z : Scheme.{u}} {θ : Z ≅ SpecR R}
  {S : Type u} [CommRing S] [Algebra R S] [Algebra.Etale R S] [Module.FaithfullyFlat R S]
  {s : ToType ((Sq (X := Z) (coef ι)).X₃.obj.obj (op (topEtale Z)))}
  {x : ToType ((Sq (X := Z) (coef ι)).X₂.obj.obj (op (obj θ S)))}

theorem WeilConjectures.P1Proper.TorsorClass.exists_lifts_descAlg_prime (hx : WeilConjectures.Etale.Torsor.Lifts s x) :
    ∃ z : ToType ((Sq (X := Z) (coef ι)).X₂.obj.obj (op (obj θ (Cd hx)))),
      WeilConjectures.Etale.Torsor.Lifts s z ∧
      (Sq (coef ι)).X₂.obj.map (homOf θ (Algebra.TensorProduct.includeRight :
          Cd hx →ₐ[R] S ⊗[R] Cd hx)).op z =
        (Sq (coef ι)).X₂.obj.map (homOf θ (Algebra.TensorProduct.includeLeft (S := R) :
          S →ₐ[R] S ⊗[R] Cd hx)).op x + (Sq (coef ι)).f.hom.app _ (hLCf hx) := by sorry
