-- Prove2me | Theorems.hex_87.hex_94.Thm_WeilConjectures_CurveTrace_GaloisPush_pushComp_id_right
-- name    : WeilConjectures.CurveTrace.GaloisPush.pushComp_id_right
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:05:43.824067+00:00
-- url     : https://prove2.me/theorems/8794fa2d-b0eb-5388-95f6-0fea00ea0b59
-- title:
--   The composition isomorphism of pushforwards with an identity on the right
-- statement:
--   For $f:X\to Y$ (universe $0$) and $H$ on $X_{ét}$, the isomorphism $(\mathrm{id}\circ f)_*H\cong\mathrm{id}_*f_*H$ followed by $\mathrm{id}_*\cong\mathrm{id}$ is the transport along $\mathrm{id}\circ f=f$.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale
set_option backward.isDefEq.respectTransparency.types false
variable {X Y : Scheme.{0}} (f : X ⟶ Y)

theorem WeilConjectures.CurveTrace.GaloisPush.pushComp_id_right (H : SmallEtaleAbelianSheaf X) :
    (smallEtalePushforwardComp f (𝟙 Y)).inv.app H ≫ (smallEtalePushforwardId Y).hom.app _ =
      (eqToHom (congrArg smallEtalePushforward (Category.comp_id f))).app H := by sorry
