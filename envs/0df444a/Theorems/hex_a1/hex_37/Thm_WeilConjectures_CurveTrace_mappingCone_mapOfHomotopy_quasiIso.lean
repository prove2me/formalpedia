-- Prove2me | Theorems.hex_a1.hex_37.Thm_WeilConjectures_CurveTrace_mappingCone_mapOfHomotopy_quasiIso
-- name    : WeilConjectures.CurveTrace.mappingCone_mapOfHomotopy_quasiIso
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T14:47:21.72891+00:00
-- url     : https://prove2.me/theorems/a137e4fd-ae53-5fab-bc7a-f302f2e3e578
-- title:
--   A map of mapping cones induced by quasi-isomorphisms is a quasi-isomorphism
-- statement:
--   Let $f:K_1\to L_1$, $g:K_2\to L_2$ be maps of cochain complexes in an abelian category, $a:K_1\to K_2$, $b:L_1\to L_2$ quasi-isomorphisms and $H$ a homotopy between $fb$ and $ag$. Then the induced map of mapping cones is a quasi-isomorphism.
-- source:
--   Standard (five lemma on the long exact sequences of mapping cones). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open CategoryTheory CategoryTheory.Pretriangulated HomologicalComplex CochainComplex
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {C : Type*} [Category* C] [Abelian C]
  {K₁ L₁ K₂ L₂ : CochainComplex C ℤ} {f : K₁ ⟶ L₁} {g : K₂ ⟶ L₂}
  {a : K₁ ⟶ K₂} {b : L₁ ⟶ L₂} (H : Homotopy (f ≫ b) (a ≫ g))

theorem WeilConjectures.CurveTrace.mappingCone_mapOfHomotopy_quasiIso [QuasiIso a] [QuasiIso b] :
    QuasiIso (mappingCone.mapOfHomotopy H) := by sorry
