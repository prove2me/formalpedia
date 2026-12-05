-- Prove2me | Theorems.hex_74.hex_72.Thm_WeilConjectures_Etale_RScri_toPush_paste
-- name    : WeilConjectures.Etale.RScri.toPush_paste
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T06:57:21.471445+00:00
-- url     : https://prove2.me/theorems/74721b2a-538c-54de-b49c-8ec40b904c69
-- title:
--   The maps to pushed-forward direct images compose along pasted squares
-- statement:
--   With pasted cartesian squares as for base change maps, the map $R^qf_*G\to(g_2g_1)_*R^qf''_*(G|_{Y''})$ of the pasted square is the map $R^qf_*G\to g_{2*}R^qf'_*(G|_{Y'})$ of the first square followed by $g_{2*}$ of the map of the second square, up to the canonical isomorphisms $(g_2g_1)_*\cong g_{2*}g_{1*}$ and $(g_2'g_1')^*\cong g_1'^*g_2'^*$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a2.hex_7d.Def_WeilConjectures_Etale_HigherDirectImageBaseChange

open WeilConjectures WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
variable {X Y X' Y' X'' Y'' : Scheme.{0}} {f : Y ⟶ X} {f' : Y' ⟶ X'} {f'' : Y'' ⟶ X''}
  {g₂ : X' ⟶ X} {g₂' : Y' ⟶ Y} {g₁ : X'' ⟶ X'} {g₁' : Y'' ⟶ Y'}
  (h₂ : IsPullback g₂' f' f g₂) (h₁ : IsPullback g₁' f'' f' g₁)

theorem WeilConjectures.Etale.RScri.toPush_paste (q : ℕ) (G : SmallEtaleAbelianSheaf Y) :
    higherDirectImageToPush (h₁.paste_horiz h₂) q G =
      higherDirectImageToPush h₂ q G ≫
        (smallEtalePushforward g₂).map (higherDirectImageToPush h₁ q ((smallEtalePullback g₂').obj G) ≫
          (smallEtalePushforward g₁).map ((higherDirectImage f'' q).map ((smallEtalePullbackComp g₁' g₂').inv.app G))) ≫
        (smallEtalePushforwardComp g₁ g₂).hom.app _ := by sorry
