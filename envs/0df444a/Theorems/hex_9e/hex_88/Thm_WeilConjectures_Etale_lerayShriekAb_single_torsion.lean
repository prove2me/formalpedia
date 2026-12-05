-- Prove2me | Theorems.hex_9e.hex_88.Thm_WeilConjectures_Etale_lerayShriekAb_single_torsion
-- name    : WeilConjectures.Etale.lerayShriekAb_single_torsion
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T09:58:02.386768+00:00
-- url     : https://prove2.me/theorems/9e886117-6496-5afe-9ce4-0fbe7f444d10
-- title:
--   $\ell$-primary torsion of $R(i,r)_!$ on a sheaf placed in any degree
-- statement:
--   Let $i:X\to P$ be an open immersion, $r:P\to S$, $W$ a sheaf on $X$ and $\ell\in\mathbb N$. If every cohomology sheaf of $R(i,r)_!(W[0])$ is killed by a power of $\ell$, then so is every cohomology sheaf of $R(i,r)_!(W[-a])$, for every $a\in\mathbb N$.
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
local notation "Hp" => DerivedCategory.Plus.homologyFunctor
local notation "Sp" => DerivedCategory.Plus.singleFunctor
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

theorem WeilConjectures.Etale.lerayShriekAb_single_torsion {X P S : Scheme.{0}} (i : X ⟶ P) [IsOpenImmersion i] (r : P ⟶ S)
    (W : SmallEtaleAbelianSheaf X) (ℓ : ℕ)
    (h0 : ∀ c : ℤ, ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ c).obj ((lerayShriekAb i r).obj ((Sp _ 0).obj W))) = 0)
    (a : ℕ) (c : ℤ) :
    ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ c).obj ((lerayShriekAb i r).obj ((Sp _ (a : ℤ)).obj W))) = 0 := by sorry
