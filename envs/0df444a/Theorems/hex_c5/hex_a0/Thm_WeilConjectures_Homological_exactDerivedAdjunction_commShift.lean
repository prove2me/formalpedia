-- Prove2me | Theorems.hex_c5.hex_a0.Thm_WeilConjectures_Homological_exactDerivedAdjunction_commShift
-- name    : WeilConjectures.Homological.exactDerivedAdjunction_commShift
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T00:05:44.386066+00:00
-- url     : https://prove2.me/theorems/c5a0fcff-aaf1-58c4-b990-6149e6306576
-- title:
--   The derived adjunction of exact adjoint functors is compatible with shifts
-- statement:
--   For an adjunction $F\dashv G$ between exact functors of abelian categories, the induced adjunction $D(F)\dashv D(G)$ on derived categories (`exactDerivedAdjunction`) is compatible with shifts: its unit and counit commute with shifts.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (1.5), pp. 21–22 ($\Delta$-functors, their composition and morphisms); Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.16.9 (tag 015F), p. 60; J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.3.5), p. 90. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_fe.hex_8b.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenAdj

open WeilConjectures
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality.TraceFK (exactDerivedAdjunction)
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.PoincareDuality.TraceFK.shriekFiniteLimitsLerayOpenAdj

theorem WeilConjectures.Homological.exactDerivedAdjunction_commShift {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    {F : A ⥤ B} {G : B ⥤ A} [F.Additive] [G.Additive] [HasDerivedCategory A] [HasDerivedCategory B]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (a : F ⊣ G) : (exactDerivedAdjunction a).CommShift ℤ := by sorry
