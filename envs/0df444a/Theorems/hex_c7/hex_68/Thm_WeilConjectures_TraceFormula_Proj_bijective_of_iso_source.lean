-- Prove2me | Theorems.hex_c7.hex_68.Thm_WeilConjectures_TraceFormula_Proj_bijective_of_iso_source
-- name    : WeilConjectures.TraceFormula.Proj.bijective_of_iso_source
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T18:00:36.579988+00:00
-- url     : https://prove2.me/theorems/c768d302-44c0-5128-a1db-9c847578bf98
-- title:
--   Bijectivity is invariant under isomorphism of the source
-- statement:
--   If $\Phi$ induces a bijection on morphisms $W\to X$ and $W\cong W'$, it induces a bijection on morphisms $W'\to X$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_fe.hex_d2.Def_WeilConjectures_TraceFormula_TriangulatedHomBijectivity

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Proj
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
variable {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] [HasZeroObject 𝒞] [HasZeroObject 𝒟]
  [HasShift 𝒞 ℤ] [HasShift 𝒟 ℤ] [Preadditive 𝒞] [Preadditive 𝒟]
  [∀ n : ℤ, (shiftFunctor 𝒞 n).Additive] [∀ n : ℤ, (shiftFunctor 𝒟 n).Additive]
  [Pretriangulated 𝒞] [Pretriangulated 𝒟]
  (Φ : 𝒞 ⥤ 𝒟) [Φ.CommShift ℤ] [Φ.IsTriangulated]

theorem WeilConjectures.TraceFormula.Proj.bijective_of_iso_source {W W' X : 𝒞} (e : W ≅ W')
    (h : Function.Bijective (mapHom Φ W X)) : Function.Bijective (mapHom Φ W' X) := by sorry
