-- Prove2me | Theorems.hex_9e.hex_97.Thm_WeilConjectures_Homological_derivedNatIso_commShift
-- name    : WeilConjectures.Homological.derivedNatIso_commShift
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T03:26:00.340077+00:00
-- url     : https://prove2.me/theorems/9e977f90-792d-5a44-b6ba-1befac5d649e
-- title:
--   The derived isomorphism induced by an isomorphism of exact functors commutes with shifts
-- statement:
--   For an isomorphism $e:F\cong G$ of exact functors between abelian categories, the induced isomorphism of derived functors $D(F)\cong D(G)$ (`derivedNatIso e`) commutes with shifts.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (1.5), pp. 21–22 ($\Delta$-functors, their composition and morphisms); Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.16.9 (tag 015F), p. 60. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b2.hex_b4.Def_WeilConjectures_CurveTrace_TraceDerivedExactFunctors

open WeilConjectures
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
open WeilConjectures.CurveTrace.FrameClass.DerivedLocal (derivedNatIso)
variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [Abelian C] [Abelian D] [Abelian E]
  [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory E]

theorem WeilConjectures.Homological.derivedNatIso_commShift {F G : C ⥤ D} [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (e : F ≅ G) : NatTrans.CommShift (derivedNatIso e).hom ℤ := by sorry
