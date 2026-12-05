-- Prove2me | Theorems.hex_b5.hex_ae.Thm_WeilConjectures_Etale_eq_of_mk_eq
-- name    : WeilConjectures.Etale.eq_of_mk_eq
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T07:08:31.008386+00:00
-- url     : https://prove2.me/theorems/b5aeffa5-364f-500b-abce-0307a742b7ff
-- title:
--   Ring maps from the strict henselization to a henselian pair are determined modulo the ideal
-- statement:
--   Let $s$ be a geometric point of $\operatorname{Spec}R$ with separably closed field and $(C,J)$ a henselian pair over $R$. Two ring maps $f,f':\mathcal O^{sh}_s\to C$ compatible with $R$ on every affine neighbourhood and agreeing modulo $J$ are equal.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 11.6 (tag 09XI): characterizations of henselian pairs (lifting along étale maps, idempotents of finite and integral algebras, Gabber's criterion), p. 30. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_5c.hex_17.Def_WeilConjectures_Etale_OShLiftOut

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open scoped TensorProduct
variable {R : Type} [CommRing R] {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (s : Spec (.of Ω) ⟶ Spec (.of R)) {C : Type} [CommRing C] [Algebra R C] (J : Ideal C)
  [HenselianRing C J]

theorem WeilConjectures.Etale.eq_of_mk_eq (f f' : OSh s →+* C)
    (hf : ∀ (V : ANbhd s) (r : R),
      f ((colimit.ι (shDiagram s) (op V.1)).hom (stageAlg s V.1 r)) = algebraMap R C r)
    (hf' : ∀ (V : ANbhd s) (r : R),
      f' ((colimit.ι (shDiagram s) (op V.1)).hom (stageAlg s V.1 r)) = algebraMap R C r)
    (hmk : ∀ x, Ideal.Quotient.mk J (f x) = Ideal.Quotient.mk J (f' x)) : f = f' := by sorry
