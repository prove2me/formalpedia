-- Prove2me | Theorems.hex_8a.hex_f3.Thm_WeilConjectures_Etale_lerayShriekAb_single_isLE
-- name    : WeilConjectures.Etale.lerayShriekAb_single_isLE
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T09:58:02.777164+00:00
-- url     : https://prove2.me/theorems/8af3bc57-0f7a-5c5a-985e-912acd180443
-- title:
--   Boundedness of $R(i,r)_!$ on a sheaf placed in any degree
-- statement:
--   Let $i:X\to P$ be an open immersion, $r:P\to S$ and $W$ a sheaf on $X$. If $R(i,r)_!(W[0])$ is concentrated in degrees $\le0$, then $R(i,r)_!(W[-a])$ is concentrated in degrees $\le a$ for every $a\in\mathbb N$.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (1.5), p. 21. Triangulated functors commute with shifts. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ea.hex_6a.Def_WeilConjectures_PoincareDuality_TraceFKLerayForgetCoefficients

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb)
local notation "Sp" => DerivedCategory.Plus.singleFunctor
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

theorem WeilConjectures.Etale.lerayShriekAb_single_isLE {X P S : Scheme.{0}} (i : X ⟶ P) [IsOpenImmersion i] (r : P ⟶ S)
    (W : SmallEtaleAbelianSheaf X) (h0 : ((lerayShriekAb i r).obj ((Sp _ 0).obj W)).IsLE 0) (a : ℕ) :
    ((lerayShriekAb i r).obj ((Sp _ (a : ℤ)).obj W)).IsLE (a : ℤ) := by sorry
