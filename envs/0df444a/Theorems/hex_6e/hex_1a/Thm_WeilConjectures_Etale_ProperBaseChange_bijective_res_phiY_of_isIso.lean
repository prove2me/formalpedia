-- Prove2me | Theorems.hex_6e.hex_1a.Thm_WeilConjectures_Etale_ProperBaseChange_bijective_res_phiY_of_isIso
-- name    : WeilConjectures.Etale.ProperBaseChange.bijective_res_phiY_of_isIso
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T14:21:37.066669+00:00
-- url     : https://prove2.me/theorems/6e1a0c20-1b8f-5de5-9591-db84fb4f7b0b
-- title:
--   If base change holds for $R^nf_*$, restriction to geometric fibres over strict henselizations is bijective
-- statement:
--   Let $Y'=Y\times_XX'$ be a cartesian square with $f:Y\to X$, $g:X'\to X$, $f':Y'\to X'$, $g':Y'\to Y$, $f$ and $f'$ quasi-compact and quasi-separated, and $s'$ a geometric point of $X'$ with separably closed field (universe $0$). If the base change map $g^{*}R^nf_*G\to R^nf'_*g'^{*}G$ is an isomorphism, then restriction along the induced map $Y'\times_{X'}\operatorname{Spec}\mathcal O^{sh}_{s'}\to Y\times_X\operatorname{Spec}\mathcal O^{sh}_{gs'}$ is bijective on $H^n$ of the pullback of $G$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 53.1 (tag 03Q9): stalks of higher direct images via the strict henselization, p. 81. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_81.hex_19.Def_WeilConjectures_Etale_GabberRestriction
import Definitions.hex_3d.hex_45.Def_WeilConjectures_Etale_StalkBaseChange

open WeilConjectures WeilConjectures.Etale
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite Abelian
open WeilConjectures.Etale WeilConjectures.Etale.ShStalk ProLim
set_option backward.isDefEq.respectTransparency.types false
variable {X Y X' Y' : Scheme.{0}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g) [QuasiCompact f] [QuasiSeparated f] [QuasiCompact f']
  [QuasiSeparated f']

theorem WeilConjectures.Etale.ProperBaseChange.bijective_res_phiY_of_isIso (n : ℕ) (G : SmallEtaleAbelianSheaf Y)
    [IsIso (higherDirectImageBaseChange h n G)] {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (s' : Spec (.of Ω) ⟶ X') :
    Function.Bijective (GabberAffine.res (phiY h s')
      ((smallEtalePullback (psh (s' ≫ g) f)).obj G) n) := by sorry
