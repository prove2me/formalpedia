-- Prove2me | Theorems.hex_4b.hex_05.Thm_WeilConjectures_Etale_sqPullIso_id
-- name    : WeilConjectures.Etale.sqPullIso_id
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T21:34:17.454506+00:00
-- url     : https://prove2.me/theorems/4b05cc13-d801-5295-972b-a88efe557e42
-- title:
--   The pullback square isomorphism for the identity square
-- statement:
--   For $v_X:X'\to X$ and the identity square $1_{X'}v_X=v_X1_X$, the induced isomorphism $1_{X'}^*v_X^*\cong v_X^*1_X^*$ followed by $1_{X'}^*\cong\mathrm{id}$ equals $v_X^*$ of $1_X^*\cong\mathrm{id}$.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.5), condition 1) (normalization $c_{1,g}=c_{f,1}=\mathrm{id}$), p. 111. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a3.hex_e1.Def_WeilConjectures_TraceFormula_AdditivityLinkBase

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (sqPullIso)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "PB" => smallEtalePullback
variable {X Y X' : Scheme.{0}}

theorem WeilConjectures.Etale.sqPullIso_id (vX : X' ⟶ X) (hsq : 𝟙 X' ≫ vX = vX ≫ 𝟙 X)
    (F : SmallEtaleAbelianSheaf X) :
    (sqPullIso (𝟙 X) vX (𝟙 X') vX hsq).hom.app F ≫ (smallEtalePullbackId X').hom.app ((PB vX).obj F) =
      (PB vX).map ((smallEtalePullbackId X).hom.app F) := by sorry
