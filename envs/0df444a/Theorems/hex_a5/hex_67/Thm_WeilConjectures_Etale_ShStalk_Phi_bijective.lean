-- Prove2me | Theorems.hex_a5.hex_67.Thm_WeilConjectures_Etale_ShStalk_Phi_bijective
-- name    : WeilConjectures.Etale.ShStalk.Phi_bijective
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T06:58:08.576328+00:00
-- url     : https://prove2.me/theorems/a5672820-10dc-5cef-ac2f-9252e16ea5ee
-- title:
--   Cohomology over the strict henselization is the colimit over étale neighbourhoods
-- statement:
--   Let $s:\operatorname{Spec}\Omega\to S$ be a geometric point with $\Omega$ separably closed, and $\mathcal O^{sh}_s$ (`OSh s`) the colimit of global sections over the affine étale neighbourhoods of $s$. For $f:Y\to S$ quasi-compact quasi-separated (universe $u$), an abelian sheaf $G$ on $Y_{ét}$ and every $q$, the map from the colimit over affine étale neighbourhoods $V$ of $s$ of $\operatorname{Ext}^q(\mathbb Z[V\times_SY],G)$ to $H^q(Y\times_S\operatorname{Spec}\mathcal O^{sh}_s,G|)$ is bijective.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 53.1 (tag 03Q9): stalks of higher direct images via the strict henselization, p. 81. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a0.hex_d9.Def_WeilConjectures_Etale_ProLimitStalk

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.ShStalk
open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
universe u
open ProLim
variable {S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S)
variable {Y : Scheme.{u}} (f : Y ⟶ S) [QuasiCompact f] [QuasiSeparated f]

theorem WeilConjectures.Etale.ShStalk.Phi_bijective (q : ℕ) (G : SmallEtaleAbelianSheaf Y) :
    Function.Bijective (Phi s f q G) := by sorry
