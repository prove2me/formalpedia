-- Prove2me | Theorems.hex_a3.hex_ba.Thm_WeilConjectures_HigherDirectImage_Curve_isUnit_mvInter_of_germ
-- name    : WeilConjectures.HigherDirectImage.Curve.isUnit_mvInter_of_germ
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T05:09:51.731151+00:00
-- url     : https://prove2.me/theorems/a3ba9b1d-baf9-5ca1-9458-e0702d9ce70d
-- title:
--   Invertibility on an intersection from germs
-- statement:
--   If $t\in\Gamma(X,V)$ has invertible germs at all points of $U\cap V$, then $t$ is invertible on $U\times_XV$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_dd.hex_12.Def_WeilConjectures_Etale_MayerVietorisEtaleComplement
import Definitions.hex_bf.hex_58.Def_WeilConjectures_HigherDirectImage_CurveMVClass

open WeilConjectures WeilConjectures.HigherDirectImage
open WeilConjectures.HigherDirectImage.Curve
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.HigherDirectImage.Curve.isUnit_mvInter_of_germ {X : Scheme.{0}} (U V : X.Opens) (t : Γ(X, V))
    (h : ∀ (y : X) (_ : y ∈ U) (hyV : y ∈ V), IsUnit (X.presheaf.germ V y hyV t)) :
    IsUnit ((mvInterToV U V).appTop (V.topIso.inv t)) := by sorry
