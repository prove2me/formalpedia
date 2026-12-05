-- Prove2me | Theorems.hex_d9.hex_2d.Thm_WeilConjectures_Etale_isLocalization_integralClosure_localization
-- name    : WeilConjectures.Etale.isLocalization_integralClosure_localization
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:09:45.00816+00:00
-- url     : https://prove2.me/theorems/d92da83f-a0f7-5ea0-8df4-29efee993df8
-- title:
--   Integral closure commutes with localization
-- statement:
--   Let $R\to Y$, $M\subseteq R$ multiplicative, $R_M=M^{-1}R$ and $Y_M=M^{-1}Y$. With the ring map `integralClosureLocalizationMap_ofLocalization` from the integral closure of $R$ in $Y$ to the integral closure of $R_M$ in $Y_M$ (induced by $Y\to Y_M$), the latter is the localization of the former at the image of $M$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 36.11 (tag 0307): integral closure commutes with localization, p. 77. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_43.hex_91.Def_WeilConjectures_Etale_IntegralClosureLocalizationMapOfLocalization
import Definitions.hex_ad.hex_3e.Def_WeilConjectures_Etale_IsUnramifiedAtOfIntegralClosureLocalizationDefs

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option linter.style.haveILetI false
variable {R Y Rₘ Yₘ : Type} [CommRing R] [CommRing Y] [Algebra R Y] (M : Submonoid R)
  [CommRing Rₘ] [CommRing Yₘ] [Algebra R Rₘ] [IsLocalization M Rₘ] [Algebra Y Yₘ] [Algebra R Yₘ]
  [Algebra Rₘ Yₘ] [IsScalarTower R Y Yₘ] [IsScalarTower R Rₘ Yₘ]

theorem WeilConjectures.Etale.isLocalization_integralClosure_localization
    [IsLocalization (Algebra.algebraMapSubmonoid Y M) Yₘ] :
    letI := (integralClosureLocalizationMap_ofLocalization (R := R) (Y := Y) (Rₘ := Rₘ) (Yₘ := Yₘ)).toAlgebra
    IsLocalization (Algebra.algebraMapSubmonoid (integralClosure R Y) M)
      (integralClosure Rₘ Yₘ) := by sorry
