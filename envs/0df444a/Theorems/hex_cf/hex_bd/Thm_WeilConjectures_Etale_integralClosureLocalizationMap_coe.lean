-- Prove2me | Theorems.hex_cf.hex_bd.Thm_WeilConjectures_Etale_integralClosureLocalizationMap_coe
-- name    : WeilConjectures.Etale.integralClosureLocalizationMap_coe
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:09:49.655155+00:00
-- url     : https://prove2.me/theorems/cfbd2539-1870-4068-aaa6-94893b53ddd0
-- title:
--   `integralClosureLocalizationMap_ofLocalization` on elements
-- statement:
--   For $y$ in the integral closure of $R$ in $Y$, its image under `integralClosureLocalizationMap_ofLocalization`, viewed in $Y_M$, is the image of $y$ under $Y\to Y_M$.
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

theorem WeilConjectures.Etale.integralClosureLocalizationMap_coe (y : integralClosure R Y) :
    (integralClosureLocalizationMap_ofLocalization (R := R) (Y := Y) (Rₘ := Rₘ) (Yₘ := Yₘ) y : Yₘ) = algebraMap Y Yₘ y := by sorry
