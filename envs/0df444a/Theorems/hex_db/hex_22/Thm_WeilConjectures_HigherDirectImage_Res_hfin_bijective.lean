-- Prove2me | Theorems.hex_db.hex_22.Thm_WeilConjectures_HigherDirectImage_Res_hfin_bijective
-- name    : WeilConjectures.HigherDirectImage.Res.hfin_bijective
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T15:40:17.148027+00:00
-- url     : https://prove2.me/theorems/db22774f-4238-5f9b-b29a-eb2f77dd90ad
-- title:
--   Cohomology of a finite pushforward by restriction
-- statement:
--   For $f:Y\to X$ finite and a sheaf $G$ on $Y_{\text{ét}}$, $h_f:H^q(X,f_*G)\to H^q(Y,G)$ (restriction, then counit) is bijective.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 55.2 (tag 03QP), p. 83. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 54.2 (tag 03QC), Leray spectral sequence, p. 82. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a8.hex_15.Def_WeilConjectures_HigherDirectImage_CurveResFinite

open WeilConjectures WeilConjectures.HigherDirectImage
open WeilConjectures.HigherDirectImage.Res
open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.GabberAffine
universe u
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
variable {X Y Z : Scheme.{u}}
variable (f : Y ⟶ X)

theorem WeilConjectures.HigherDirectImage.Res.hfin_bijective [IsFinite f] (G : SmallEtaleAbelianSheaf Y) (q : ℕ) :
    Function.Bijective (hfin f G q) := by sorry
