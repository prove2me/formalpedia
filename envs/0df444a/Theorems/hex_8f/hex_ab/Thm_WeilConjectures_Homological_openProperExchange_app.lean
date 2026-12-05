-- Prove2me | Theorems.hex_8f.hex_ab.Thm_WeilConjectures_Homological_openProperExchange_app
-- name    : WeilConjectures.Homological.openProperExchange_app
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T10:00:27.596345+00:00
-- url     : https://prove2.me/theorems/8fab3c49-2ef6-528c-9652-ff903ea7f25f
-- title:
--   The open-proper exchange on a diagram is computed objectwise
-- statement:
--   For a diagram $E$, the component at $x$ of the open-proper exchange of $E$ (`openProperExchange … E`) equals the component of the exchange of the identity diagram at $E(x)$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.5 (5.1.5.2), p. 215. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6f.hex_35.Def_WeilConjectures_Etale_OpenProperExchange_OpenProperDerivedExchange

open WeilConjectures
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale



set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.PoincareDuality.TraceFK.shriekFiniteLimitsLerayExchange

theorem WeilConjectures.Homological.openProperExchange_app {U P X V Y : Scheme.{0}} (jP : P ⟶ X) [IsOpenImmersion jP] (r : P ⟶ V)
    (g : X ⟶ Y) (jV : V ⟶ Y) [IsOpenImmersion jV] (H : IsPullback jP r g jV) (j : U ⟶ P) [IsOpenImmersion j]
    {D : Type*} [Category* D] (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf U)) (x : D) :
    (WeilConjectures.Etale.OpenProperExchange.openProperExchange jP r g jV H j E).app x = (WeilConjectures.Etale.OpenProperExchange.openProperExchange jP r g jV H j (𝟭 (DerivedCategory.Plus (SmallEtaleAbelianSheaf U)))).app (E.obj x) := by sorry
