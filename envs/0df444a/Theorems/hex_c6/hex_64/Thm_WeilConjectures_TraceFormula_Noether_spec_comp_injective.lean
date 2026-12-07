-- Prove2me | Theorems.hex_c6.hex_64.Thm_WeilConjectures_TraceFormula_Noether_spec_comp_injective
-- name    : WeilConjectures.TraceFormula.Noether.spec_comp_injective
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T18:34:58.170161+00:00
-- url     : https://prove2.me/theorems/c6640d68-c9f1-5d8b-912f-2f90ed513b12
-- title:
--   Field-valued points are determined after a field extension
-- statement:
--   For a field embedding $\iota:L\to K$ and two $L$-points $y,y'$ of a scheme $X$, if they agree after composing with $\operatorname{Spec}K\to\operatorname{Spec}L$ then $y=y'$.
-- source:
--   Standard. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.TraceFormula.Noether.spec_comp_injective {L K : Type} [Field L] [Field K] (ι : L →+* K) {X : Scheme.{0}}
    {y y' : Spec (.of L) ⟶ X}
    (h : Spec.map (CommRingCat.ofHom ι) ≫ y = Spec.map (CommRingCat.ofHom ι) ≫ y') : y = y' := by sorry
