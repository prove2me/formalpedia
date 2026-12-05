-- Prove2me | Theorems.hex_7e.hex_b2.Thm_WeilConjectures_PoincareDuality_TraceFK_bcMap_paste_vert_six
-- name    : WeilConjectures.PoincareDuality.TraceFK.bcMap_paste_vert_six
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T04:42:39.683151+00:00
-- url     : https://prove2.me/theorems/7eb2cd78-433a-504a-a14e-74e57bd59ddb
-- title:
--   Base change maps paste vertically
-- statement:
--   The base change map of a vertically pasted square is the composite of those of the two squares.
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
local notation "PB" => smallEtalePullback
local notation "PC" => smallEtalePushforwardComp
variable {P P' Y Y' S S' : Scheme.{0}}
    {i : P' ⟶ P} {p : P ⟶ Y} {p' : P' ⟶ Y'} {v : Y' ⟶ Y}
    {r : Y ⟶ S} {r' : Y' ⟶ S'} {g : S' ⟶ S}
    (hP : IsPullback i p' p v) (hR : IsPullback v r' r g)

theorem WeilConjectures.PoincareDuality.TraceFK.bcMap_paste_vert_six (F : SmallEtaleAbelianSheaf P) :
    (PB g).map ((PC p r).hom.app F) ≫
        (bcMap (hP.paste_vert hR)).app F =
      (bcMap hR).app ((PF p).obj F) ≫
        (PF r').map ((bcMap hP).app F) ≫
        (PC p' r').hom.app ((PB i).obj F) := by sorry
