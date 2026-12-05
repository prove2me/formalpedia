-- Prove2me | Theorems.hex_59.hex_dc.Thm_WeilConjectures_Etale_shriekCartesianIso_id
-- name    : WeilConjectures.Etale.shriekCartesianIso_id
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T22:39:03.253331+00:00
-- url     : https://prove2.me/theorems/59dc5161-235f-55ac-a03f-05c96d8111ed
-- title:
--   Base change of $j_!$ for the identity square is normalized on sheaves
-- statement:
--   Same statement as `shriekBaseChangePlus_id` for the base change isomorphism on abelian sheaves (`shriekCartesianIso`).
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.2, p. 214; J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.5), condition 1) (normalization $c_{1,g}=c_{f,1}=\mathrm{id}$), p. 111. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_42.hex_b4.Def_WeilConjectures_CurveTrace_ShriekCartesianUnit
import Definitions.hex_6b.hex_b1.Def_WeilConjectures_Etale_SplitCovers

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "PB" => smallEtalePullback
variable {X Y X' : Scheme.{0}}

theorem WeilConjectures.Etale.shriekCartesianIso_id (vX : X' ⟶ X) (h : IsPullback vX (𝟙 X') (𝟙 X) vX)
    (F : SmallEtaleAbelianSheaf X) :
    (shriekCartesianIso (𝟙 X) vX vX (𝟙 X') h).hom.app F ≫
        (shriekIdIso X').hom.app ((PB vX).obj F) =
      (PB vX).map ((shriekIdIso X).hom.app F) := by sorry
