-- Prove2me | Theorems.hex_8c.hex_4d.Thm_WeilConjectures_Etale_RSts_res_fibre_changed_coeff
-- name    : WeilConjectures.Etale.RSts.res_fibre_changed_coeff
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T20:06:20.744667+00:00
-- url     : https://prove2.me/theorems/8c4d6570-3901-59fa-9c00-e7c1bc4e60ab
-- title:
--   Restriction to a fibre of a global class with changed coefficients
-- statement:
--   For $g:Y'\to Y$, abelian sheaves $F,G'$ on $Y$ and $H_1,H_2$ on $Y'$, maps $\kappa:F\to G'$, $C:g^*G'\to H_1$, $T:H_1\to H_2$ and $\xi\in\operatorname{Ext}^q$ from the free sheaf on the terminal object to $F$, applying $T$ and $C$ to the restriction along $g$ of $\xi$ composed with $\kappa$ equals the restriction of $\xi$ along $g$ composed with $g^*\kappa$, $C$ and $T$.
-- source:
--   Auxiliary step, of this formalization, in the proof of “The chart trace commutes with étale base change on stalks”, which follows E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter II, §1, Lemma 1.9 and the trace $S_{X/S}=S_{\mathbb A^d_S/S}\circ S_{X/\mathbb A^d_S}$ attached to an étale chart, pp. 140–141 (PDF pp. 156–157). E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter I, Theorem 8.7 (1), p. 91 (PDF p. 107). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_81.hex_19.Def_WeilConjectures_Etale_GabberRestriction
import Definitions.hex_34.hex_b7.Def_WeilConjectures_P1Proper_ElemFibTorsion

open WeilConjectures WeilConjectures.Etale
set_option autoImplicit false
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.RSts.res_fibre_changed_coeff {Y Y' : Scheme.{0}} (g : Y' ⟶ Y) {F G' : SmallEtaleAbelianSheaf Y}
    {H₁ H₂ : SmallEtaleAbelianSheaf Y'} (κ : F ⟶ G') (C : (smallEtalePullback g).obj G' ⟶ H₁) (T : H₁ ⟶ H₂)
    (q : ℕ) (ξ : Abelian.Ext (freeSheaf (smallEtaleSiteTopology Y) (topEtale Y)) F q) :
    Sheaf.H.map T q (Sheaf.H.map C q (pullbackCoeff g ((smallEtalePullbackPushforwardAdjunction g).unit.app G') q
      (WeilConjectures.P1Proper.ElemFib.extTopEquiv G' q (ξ.comp (Abelian.Ext.mk₀ κ) (add_zero q))))) =
    WeilConjectures.P1Proper.ElemFib.extTopEquiv H₂ q
      ((GabberAffine.res g F q ξ).comp (Abelian.Ext.mk₀ ((smallEtalePullback g).map κ ≫ C ≫ T)) (add_zero q)) := by sorry
