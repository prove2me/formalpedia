-- Prove2me | Theorems.hex_9b.hex_a6.Thm_WeilConjectures_Homological_cochainHomologyNatIso_shift
-- name    : WeilConjectures.Homological.cochainHomologyNatIso_shift
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T21:18:49.137578+00:00
-- url     : https://prove2.me/theorems/9ba60bfe-3ceb-5391-95c2-e7fe7f6ee869
-- title:
--   $H^aF\cong FH^a$ on complexes commutes with shifts
-- statement:
--   For an exact $F$, $n+a=a'$ and a complex $K$: `cHN F a` at $K[n]$ followed by $F(H^a(K[n])\cong H^{a'}K)$ equals $H^a$ of $F(K[n])\cong(FK)[n]$, $H^a((FK)[n])\cong H^{a'}(FK)$ and `cHN F a'` at $K$.
-- source:
--   Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.16.9 (tag 015F), p. 60 (an exact functor is computed termwise, hence commutes with cohomology); J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (1.5), pp. 21–22 ($\Delta$-functors, their composition and morphisms). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b8.hex_6f.Def_WeilConjectures_PoincareDuality_TraceFKExactHomologyNat

open WeilConjectures
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
open private WeilConjectures.PoincareDuality.TraceFK.cochainHomologyNatIso from Definitions.hex_b8.hex_6f.Def_WeilConjectures_PoincareDuality_TraceFKExactHomologyNat
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
local notation "cHN" => WeilConjectures.PoincareDuality.TraceFK.cochainHomologyNatIso

theorem WeilConjectures.Homological.cochainHomologyNatIso_shift (n a a' : ℤ) (h : n + a = a') (K : CochainComplex A ℤ) :
    (cHN F a).hom.app (K⟦n⟧) ≫
        F.map (((HomologicalComplex.homologyFunctor A (.up ℤ) 0).shiftIso n a a' h).hom.app K) =
      (HomologicalComplex.homologyFunctor B (.up ℤ) a).map
          (((F.mapHomologicalComplex (.up ℤ)).commShiftIso n).hom.app K) ≫
        ((HomologicalComplex.homologyFunctor B (.up ℤ) 0).shiftIso n a a' h).hom.app
          ((F.mapHomologicalComplex (.up ℤ)).obj K) ≫
        (cHN F a').hom.app K := by sorry
