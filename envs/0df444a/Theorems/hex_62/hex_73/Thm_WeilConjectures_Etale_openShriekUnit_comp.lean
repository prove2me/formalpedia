-- Prove2me | Theorems.hex_62.hex_73.Thm_WeilConjectures_Etale_openShriekUnit_comp
-- name    : WeilConjectures.Etale.openShriekUnit_comp
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T10:13:53.705646+00:00
-- url     : https://prove2.me/theorems/62737d5f-fb25-56dd-8ae3-e141b8b89179
-- title:
--   Units of the derived extension by zero along a composite of open immersions
-- statement:
--   Let $v:X\to T$ and $t:T\to P$ be open immersions and $K\in D^+(X)$. The unit $K\to(tv)^*(tv)_!K$ of $(tv)_!\dashv(tv)^*$ on $D^+$ (`oSA`), followed by $(tv)^*$ of $(tv)_!\cong t_!v_!$ (`pPSC`), equals the unit of $v$ at $K$, followed by $v^*$ of the unit of $t$ at $v_!K$, followed by the inverse of $(tv)^*\cong v^*t^*$ (`pullPlusRestrComp`).
-- source:
--   Stacks Project, chapter Categories (chapter PDF compiled 2026-07-14), Lemma 4.24.8 (tag 0B65) and Lemma 4.24.9 (tag 0DV0), p. 38; J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.3.5), p. 90 (conjugate transformations of adjoint functors). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_9c.hex_fa.Def_WeilConjectures_Etale_OpenShriekUnitCompDefs

attribute [local instance] WeilConjectures.Etale.l2ruShriekLimits

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullPlus)

open private WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp from Definitions.hex_fb.hex_73.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenExchange
open private WeilConjectures.PoincareDuality.TraceFK.openShriekAdjunction from Definitions.hex_fe.hex_8b.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenAdj
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
local notation "oSA" => WeilConjectures.PoincareDuality.TraceFK.openShriekAdjunction
local notation "pPSC" => WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp

theorem WeilConjectures.Etale.openShriekUnit_comp {X T P : Scheme.{0}} (v : X ⟶ T) [IsOpenImmersion v] (t : T ⟶ P)
    [IsOpenImmersion t] (K : DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) :
    (oSA (v ≫ t)).unit.app K ≫ (pullPlus (restr (v ≫ t))).map ((pPSC v t).hom.app K) =
      (oSA v).unit.app K ≫ (pullPlus (restr v)).map ((oSA t).unit.app ((pullPlus (shriek v)).obj K)) ≫
        (pullPlusRestrComp v t).inv.app ((pullPlus (shriek t)).obj ((pullPlus (shriek v)).obj K)) := by sorry
