-- Prove2me | Theorems.hex_b7.hex_f9.Thm_WeilConjectures_PoincareDuality_FinPush_hcPushEquiv_comp
-- name    : WeilConjectures.PoincareDuality.FinPush.hcPushEquiv_comp
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T17:55:12.269695+00:00
-- url     : https://prove2.me/theorems/b7f98eba-05d7-54fa-84ef-ea09a0964bf0
-- title:
--   The identification along a finite map respects the pairing
-- statement:
--   `hcPushEquiv` is compatible with composition with Ext classes.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_3e.hex_d9.Def_WeilConjectures_Etale_FinPointRadHeavy
import Definitions.hex_7a.hex_5b.Def_WeilConjectures_Etale_FiniteSplitResidueFieldsPolynomial
import Definitions.hex_35.hex_1f.Def_WeilConjectures_Etale_IntegralLimitPushHeavy
import Definitions.hex_0f.hex_16.Def_WeilConjectures_PoincareDuality_FiniteEtalePushHeavy3
import Mathlib

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.FinPush
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] WeilConjectures.PoincareDuality.FinPush.shriek_pfl
variable {X X'' D : Scheme.{0}} (i : D ⟶ X) [IsClosedImmersion i] (f : X'' ⟶ X) [IsFinite f]
attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

theorem WeilConjectures.PoincareDuality.FinPush.hcPushEquiv_comp {F G : SmallEtaleAbelianSheaf (pullback (jCompl i) f)} {r s n : ℕ}
    (x : SmallEtaleCohomology X ((shriek (jCompl i)).obj
      ((smallEtalePushforward (pullback.fst (jCompl i) f)).obj F)) r) (z : Ext F G s)
    (h : r + s = n) :
    hcPushEquiv i f G n (x.comp ((z.mapExactFunctor
        (smallEtalePushforward (pullback.fst (jCompl i) f))).mapExactFunctor (shriek (jCompl i))) h) =
      (hcPushEquiv i f F r x).comp (z.mapExactFunctor (shriek (pullback.snd (jCompl i) f))) h := by sorry
