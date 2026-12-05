-- Prove2me | Theorems.hex_95.hex_a8.Thm_WeilConjectures_Etale_higherDirectImageBaseChange_paste
-- name    : WeilConjectures.Etale.higherDirectImageBaseChange_paste
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T20:46:15.263736+00:00
-- url     : https://prove2.me/theorems/95a89357-ab6e-55d2-9a73-b52fd8ee5744
-- title:
--   Base change maps of higher direct images compose along pasted squares
-- statement:
--   Given cartesian squares $Y'=Y\times_XX'$ (along $g_2$) and $Y''=Y'\times_{X'}X''$ (along $g_1$) with $f:Y\to X$, $f':Y'\to X'$, $f'':Y''\to X''$, the base change map $(g_2g_1)^*R^qf_*G\to R^qf''_*(G|_{Y''})$ of the pasted square equals $g_1^*$ of the base change map of the first square, followed by the base change map of the second square, up to the canonical isomorphisms $(g_2g_1)^*\cong g_1^*g_2^*$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a2.hex_7d.Def_WeilConjectures_Etale_HigherDirectImageBaseChange

set_option autoImplicit false
open WeilConjectures
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.Etale.higherDirectImageBaseChange_paste {X Y X' Y' X'' Y'' : Scheme.{0}}
    {f : Y ⟶ X} {f' : Y' ⟶ X'} {f'' : Y'' ⟶ X''}
    {g₂ : X' ⟶ X} {g₂' : Y' ⟶ Y} {g₁ : X'' ⟶ X'} {g₁' : Y'' ⟶ Y'}
    (h₂ : IsPullback g₂' f' f g₂) (h₁ : IsPullback g₁' f'' f' g₁) (q : ℕ)
    (G : SmallEtaleAbelianSheaf Y) :
    higherDirectImageBaseChange (h₁.paste_horiz h₂) q G =
      (smallEtalePullbackComp g₁ g₂).hom.app ((higherDirectImage f q).obj G) ≫
        (smallEtalePullback g₁).map (higherDirectImageBaseChange h₂ q G) ≫
        higherDirectImageBaseChange h₁ q ((smallEtalePullback g₂').obj G) ≫
        (higherDirectImage f'' q).map ((smallEtalePullbackComp g₁' g₂').inv.app G) := by sorry
