-- Prove2me | Theorems.hex_59.hex_96.Thm_WeilConjectures_PoincareDuality_TraceFK_bcTheta_paste_vert_six
-- name    : WeilConjectures.PoincareDuality.TraceFK.bcTheta_paste_vert_six
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T04:42:40.338484+00:00
-- url     : https://prove2.me/theorems/5996ad0b-2d10-51f8-a219-08e8c666c6b4
-- title:
--   Base change of pushforwards pastes vertically
-- statement:
--   The base change comparison of pushforwards of a vertically pasted square is the composite of those of the squares.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_cc.hex_dd.Def_WeilConjectures_Etale_FiniteBaseChange

open WeilConjectures
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
local notation "PF" => smallEtalePushforward
local notation "PC" => smallEtalePushforwardComp
variable {P P' Y Y' S S' : Scheme.{0}}
    {i : P' ⟶ P} {p : P ⟶ Y} {p' : P' ⟶ Y'} {v : Y' ⟶ Y}
    {r : Y ⟶ S} {r' : Y' ⟶ S'} {g : S' ⟶ S}
    (hP : IsPullback i p' p v) (hR : IsPullback v r' r g)

theorem WeilConjectures.PoincareDuality.TraceFK.bcTheta_paste_vert_six (H : SmallEtaleAbelianSheaf P') :
    (PC p r).hom.app ((PF i).obj H) ≫
        (bcTheta (hP.paste_vert hR)).app H =
      (PF r).map ((bcTheta hP).app H) ≫
        (bcTheta hR).app ((PF p').obj H) ≫
        (PF g).map ((PC p' r').hom.app H) := by sorry
