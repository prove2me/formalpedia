-- Prove2me | Theorems.hex_4e.hex_44.Thm_WeilConjectures_Homological_openShriekAdjunction_commShift
-- name    : WeilConjectures.Homological.openShriekAdjunction_commShift
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T00:05:47.419907+00:00
-- url     : https://prove2.me/theorems/4e44d4d3-5473-591a-a12f-e994038434f8
-- title:
--   The derived adjunction $j_!\dashv j^*$ for an open immersion is compatible with shifts
-- statement:
--   For an open immersion $j:X\to Y$, the derived adjunction $j^+_!\dashv j^{*+}$ (`openShriekAdjunction j`) is compatible with shifts.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.1, p. 213; J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (1.5), pp. 21–22 ($\Delta$-functors, their composition and morphisms). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_fe.hex_8b.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenAdj

open WeilConjectures
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale


open private WeilConjectures.PoincareDuality.TraceFK.openShriekAdjunction from Definitions.hex_fe.hex_8b.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenAdj
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.PoincareDuality.TraceFK.shriekFiniteLimitsLerayOpenAdj

theorem WeilConjectures.Homological.openShriekAdjunction_commShift {X Y : Scheme.{0}} (j : X ⟶ Y) [IsOpenImmersion j] :
    (WeilConjectures.PoincareDuality.TraceFK.openShriekAdjunction j).CommShift ℤ := by sorry
