-- Prove2me | Theorems.hex_b7.hex_b8.Thm_WeilConjectures_Etale_extQEquiv_pullbackExt
-- name    : WeilConjectures.Etale.extQEquiv_pullbackExt
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T05:10:46.765158+00:00
-- url     : https://prove2.me/theorems/b7b843cf-5a50-5c19-9352-3057e4e8fb54
-- title:
--   The identification $\operatorname{Ext}^s(\Lambda,Q)\cong H^s(\Lambda)$ commutes with restriction
-- statement:
--   $Q=\mathbb Q_\ell/\mathbb Z_\ell$, and $Q_X$ is the constant sheaf. $H^i(X,\Lambda)$ denotes étale cohomology with coefficients $\Lambda=\mathbb Z/\ell^{\nu+1}$. For $g:Y\to X$ and $y\in\operatorname{Ext}^s_X(\Lambda_X,Q_X)$, the identification $\operatorname{Ext}^s(\Lambda,Q)\cong H^s(\cdot,\Lambda)$ (through the $\ell^{\nu+1}$-torsion of $Q$) carries the pullback of $y$ along $g$ to the pullback of its image: $e_Y(g^*y)=g^*e_X(y)$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a8.hex_19.Def_WeilConjectures_PoincareDuality_CurveTraceExtDual

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality

theorem WeilConjectures.Etale.extQEquiv_pullbackExt (ℓ : ℕ) [Fact ℓ.Prime]
    {X Y : Scheme.{0}} (g : Y ⟶ X) (ν s : ℕ) (y : Ext (const X (Lam.{0} ℓ ν)) (qSh ℓ X) s) :
    extQEquiv ℓ Y ν s (pullbackExt g (Lam.{0} ℓ ν) (qAb ℓ) s y) =
      pullbackFin ℓ g ν s (extQEquiv ℓ X ν s y) := by sorry
