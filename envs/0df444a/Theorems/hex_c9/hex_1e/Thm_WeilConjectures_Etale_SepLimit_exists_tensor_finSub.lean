-- Prove2me | Theorems.hex_c9.hex_1e.Thm_WeilConjectures_Etale_SepLimit_exists_tensor_finSub
-- name    : WeilConjectures.Etale.SepLimit.exists_tensor_finSub
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T06:57:39.96861+00:00
-- url     : https://prove2.me/theorems/c91e096b-acff-5f85-9f25-a7671b1335ed
-- title:
--   Elements of $C\otimes_FK_s$ come from a finite subextension
-- statement:
--   Let $K_s/F$ be algebraic and $C$ an $F$-algebra. Every $x\in C\otimes_FK_s$ is the image of some $y\in C\otimes_FL$ for a finite subextension $L$ of $K_s/F$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 12.9 (tag 00DD), p. 24. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_83.hex_b7.Def_WeilConjectures_Etale_SepLimit_IsLimitEtaleConeDefs

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.SepLimit
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct IntermediateField
variable (F Ks : Type) [Field F] [Field Ks] [Algebra F Ks]
variable (C : Type) [CommRing C] [Algebra F C]

theorem WeilConjectures.Etale.SepLimit.exists_tensor_finSub [Algebra.IsAlgebraic F Ks] (x : C ⊗[F] Ks) :
    ∃ (L : FinSub F Ks) (y : C ⊗[F] L.1),
      Algebra.TensorProduct.map (AlgHom.id F C) (IsScalarTower.toAlgHom F L.1 Ks) y = x := by sorry
