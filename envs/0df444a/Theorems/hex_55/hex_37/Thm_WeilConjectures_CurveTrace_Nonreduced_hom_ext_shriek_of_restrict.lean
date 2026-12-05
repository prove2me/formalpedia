-- Prove2me | Theorems.hex_55.hex_37.Thm_WeilConjectures_CurveTrace_Nonreduced_hom_ext_shriek_of_restrict
-- name    : WeilConjectures.CurveTrace.Nonreduced.hom_ext_shriek_of_restrict
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T04:45:27.377691+00:00
-- url     : https://prove2.me/theorems/5537324b-3a66-57b7-8a86-3ee9b7f3e397
-- title:
--   Maps into an extension by zero are determined on the open subset
-- statement:
--   Let $j_Y:Y\to P$ be an open immersion, $H$ a sheaf on $P$, $M$ a sheaf on $Y$ and $\varphi,\psi:H\to j_{Y!}M$. If $j_Y^*\varphi=j_Y^*\psi$, then $\varphi=\psi$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 59.29.10 (tag 03PU), p. 38; Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 59.70.3 (tag 03S5), p. 114. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek

open WeilConjectures WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.CurveTrace.Nonreduced.hom_ext_shriek_of_restrict {Y P : Scheme.{0}} (jY : Y ⟶ P) [IsOpenImmersion jY]
    {H : SmallEtaleAbelianSheaf P} {M : SmallEtaleAbelianSheaf Y} (φ ψ : H ⟶ (shriek jY).obj M)
    (h : (smallEtalePullback jY).map φ = (smallEtalePullback jY).map ψ) : φ = ψ := by sorry
