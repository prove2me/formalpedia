-- Prove2me | Theorems.hex_94.hex_44.Thm_WeilConjectures_Etale_hom_to_constant_eq_of_generic_stalk
-- name    : WeilConjectures.Etale.hom_to_constant_eq_of_generic_stalk
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:57:13.306399+00:00
-- url     : https://prove2.me/theorems/94447d3c-6b81-5b5a-b3e3-d9c0a74bf3ec
-- title:
--   Maps to a constant sheaf on a curve with normal reduction are determined at the generic point
-- statement:
--   In the setting of `constant_subsheaf_isZero_of_generic_stalk`, two maps $\varphi,\psi:H\to(\mathbb Z/n)_Y$ of abelian étale sheaves that agree on stalks at $\bar\eta$ are equal.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 59.45.4 (tag 03SI), p. 67; Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Remark 59.23.2 (tag 03P5), p. 27; Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Remark 59.29.8 (tag 04FN), p. 36. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_54.hex_c8.Def_WeilConjectures_Etale_RootsOfUnity

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.Etale.hom_to_constant_eq_of_generic_stalk
    (Y : Scheme.{0}) [instNoetherian : IsLocallyNoetherian Y]
    [instIrreducible : IrreducibleSpace Y]
    (hNormal : ∀ x : Y.nilradical.subscheme,
      IsDomain (Y.nilradical.subscheme.presheaf.stalk x) ∧
        IsIntegrallyClosed (Y.nilradical.subscheme.presheaf.stalk x))
    (n : ℕ) (Ω : Type) [instField : Field Ω]
    [instSepClosed : IsSepClosed Ω] (η : Spec (CommRingCat.of Ω) ⟶ Y)
    (hη : η (default : Spec (CommRingCat.of Ω)) = genericPoint Y)
    (H : SmallEtaleAbelianSheaf Y) (φ ψ : H ⟶ constZN Y n)
    (h : (Scheme.pointSmallEtale η).sheafFiber.map φ =
      (Scheme.pointSmallEtale η).sheafFiber.map ψ) : φ = ψ := by sorry
