-- Prove2me | Theorems.hex_b3.hex_73.Thm_WeilConjectures_Etale_sheafFiber_surjective_of_pullback
-- name    : WeilConjectures.Etale.sheafFiber_surjective_of_pullback
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:58:20.133169+00:00
-- url     : https://prove2.me/theorems/b37318bf-aa74-53c6-b653-5789a56f0f29
-- title:
--   Surjectivity on stalks of a map to a constant sheaf, after pullback
-- statement:
--   Let $v:Y'\to Y$, $\varphi:X\to A_Y$ and $\psi:X'\to A_{Y'}$ maps to constant sheaves, and $\alpha:X'\cong v^*X$ with $\psi=(v^*A\cong A)\circ v^*\varphi\circ\alpha$. For a geometric point $s$ of $Y'$: if $\varphi$ is surjective on stalks at $v\circ s$, then $\psi$ is surjective on stalks at $s$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 36.2 (tag 03Q1): stalks of a pullback, p. 48. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d5.hex_e0.Def_FiniteFields_Etale_ConstantPullbackCoherence
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

set_option autoImplicit false
open WeilConjectures
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.Etale.sheafFiber_surjective_of_pullback {Y Y' : Scheme.{0}} (v : Y' ⟶ Y)
    {X : SmallEtaleAbelianSheaf Y} {X' : SmallEtaleAbelianSheaf Y'} (A : Ab.{1}) (φ : X ⟶ const Y A)
    (ψ : X' ⟶ const Y' A) (α : X' ≅ (smallEtalePullback v).obj X)
    (h : ψ = α.hom ≫ (smallEtalePullback v).map φ ≫ (constIso v A).hom)
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Y')
    (hs : Function.Surjective ((Scheme.pointSmallEtale (s ≫ v)).sheafFiber.map φ)) :
    Function.Surjective ((Scheme.pointSmallEtale s).sheafFiber.map ψ) := by sorry
