-- Prove2me | Theorems.hex_49.hex_4e.Thm_WeilConjectures_Etale_algPt_comp_spec_preimage_algebraic
-- name    : WeilConjectures.Etale.algPt_comp_spec_preimage_algebraic
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T05:06:29.615439+00:00
-- url     : https://prove2.me/theorems/494e1443-9502-56b4-a628-b635e9ccb241
-- title:
--   Algebraicity of residue fields over B passes to their algebraic closures
-- statement:
--   Let $\varphi:B\to C$ be a ring map and $x\in\operatorname{Spec}C$ such that every element of the residue field $\kappa(x)$ is a root of a nonzero polynomial with coefficients in the image of $B$. Then every element of an algebraic closure $\overline{\kappa(x)}$ is a root of a nonzero polynomial with coefficients in the image of $B$ under the composite $B\to C\to\kappa(x)\to\overline{\kappa(x)}$ (the ring map of the geometric point $\operatorname{Spec}\overline{\kappa(x)}\to\operatorname{Spec}C\to\operatorname{Spec}B$).
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 36.17 (tag 00GQ) and transitivity of algebraic extensions, p. 79. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_cc.hex_dd.Def_WeilConjectures_Etale_FiniteBaseChange

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Polynomial
open WeilConjectures.Etale

theorem WeilConjectures.Etale.algPt_comp_spec_preimage_algebraic {B C : Type} [CommRing B] [CommRing C] (φ : B →+* C)
    (x : Spec (.of C)) [hxPrime : x.asIdeal.IsPrime]
    (hκ : ∀ y : x.asIdeal.ResidueField, ∃ q : B[X],
      q.map ((algebraMap C x.asIdeal.ResidueField).comp φ) ≠ 0 ∧
      (q.map ((algebraMap C x.asIdeal.ResidueField).comp φ)).eval y = 0) :
    ∀ y : AlgebraicClosure ((Spec (.of C)).residueField x), ∃ p : Polynomial B,
      p.map (Spec.preimage (algPt (Spec (.of C)) x ≫ Spec.map (CommRingCat.ofHom φ))).hom ≠ 0 ∧
      (p.map (Spec.preimage (algPt (Spec (.of C)) x ≫
        Spec.map (CommRingCat.ofHom φ))).hom).eval y = 0 := by sorry
