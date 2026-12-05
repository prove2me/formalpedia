-- Prove2me | Theorems.hex_4e.hex_69.Thm_WeilConjectures_Etale_pullbackComp_right_id
-- name    : WeilConjectures.Etale.pullbackComp_right_id
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:58:11.939194+00:00
-- url     : https://prove2.me/theorems/4e69a447-d18c-51fd-a0f2-80c2405b53a2
-- title:
--   The composition isomorphism of pullbacks with an identity
-- statement:
--   For $f:X\to Y$, the transport along $f=f\circ 1_Y$ followed by $(f\circ1_Y)^*\cong f^*1_Y^*$ is the inverse of $f^*$ applied to $1_Y^*\cong\mathrm{id}$ followed by the unitor.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.5), condition 1) (normalization), p. 111. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "PB" => smallEtalePullback
variable {X Y X' : Scheme.{0}}

theorem WeilConjectures.Etale.pullbackComp_right_id (f : X ⟶ Y) :
    eqToHom (congrArg (fun a : X ⟶ Y ↦ PB a) (Category.comp_id f).symm) ≫
        (smallEtalePullbackComp f (𝟙 Y)).hom =
      (Functor.isoWhiskerRight (smallEtalePullbackId Y) (PB f) ≪≫ Functor.leftUnitor (PB f)).inv := by sorry
