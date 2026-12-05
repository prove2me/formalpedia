-- Prove2me | Theorems.hex_4b.hex_fa.Thm_WeilConjectures_Homological_rightDerivedCompositionNatIso_rfShift
-- name    : WeilConjectures.Homological.rightDerivedCompositionNatIso_rfShift
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T20:46:29.848811+00:00
-- url     : https://prove2.me/theorems/4bfa178b-600d-541f-8743-418a7371281e
-- title:
--   The composition isomorphism of right derived functors commutes with the shift step
-- statement:
--   Let $F:\mathcal A\to\mathcal B$, $G:\mathcal B\to\mathcal C$ be additive functors between abelian categories with enough injectives (with $F$ preserving injectives as required). For $K\in D^+(\mathcal A)$, the composition isomorphism $R(GF)\cong RG\circ RF$ is compatible with the shift steps: at $K[1]$ followed by $RG$ of the step of $RF$ and the step of $RG$ equals the step of $R(GF)$ followed by the composition isomorphism at $K$ shifted by $1$.
--   A *shift step* for a functor $F$ between derived categories (`ShiftStep F`) is a natural isomorphism $F(K[1])\cong F(K)[1]$; for right derived functors it is `rfShift`, and for a functor commuting with shifts it is `ShiftStep.ofCommShift`. A natural transformation $\tau:F\to G$ is *compatible* with steps $\sigma$, $\sigma'$ (`ShiftStep.Compat`) when $\sigma'\circ\tau_{K[1]}=\tau_K[1]\circ\sigma$ for all $K$ (`CompatAt` at one object). `singleRead σ n m` is the resulting identification $H^{n+m}F(A[-n])\cong H^mF(A[0])$.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (1.5), p. 21, (2.1.1), pp. 38–39, and (2.2.7), pp. 45–46; Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.22.1 (tag 015M), p. 74, and Lemma 13.14.16 (tag 05T2), p. 53. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f7.hex_61.Def_WeilConjectures_PoincareDuality_TraceFKDerivedComposeNat
import Definitions.hex_ba.hex_15.Def_WeilConjectures_TraceFormula_AdditivityNaturalShift

open WeilConjectures
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
open WeilConjectures.TraceFormula.Additivity (rfShift)
open WeilConjectures.PoincareDuality.TraceFK (rightDerivedCompositionNatIso)
variable {A B C : Type*} [Category* A] [Category* B] [Category* C] [Abelian A] [Abelian B] [Abelian C]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]

theorem WeilConjectures.Homological.rightDerivedCompositionNatIso_rfShift [EnoughInjectives A] [EnoughInjectives B] (F : A ⥤ B) (G : B ⥤ C)
    [F.Additive] [G.Additive] [F.PreservesInjectiveObjects] (K : DerivedCategory.Plus A) :
    (rightDerivedCompositionNatIso F G).hom.app (K⟦(1 : ℤ)⟧) ≫
        G.rightDerivedFunctorPlus.map ((rfShift F).app K) ≫ (rfShift G).app (F.rightDerivedFunctorPlus.obj K) =
      (rfShift (F ⋙ G)).app K ≫ ((rightDerivedCompositionNatIso F G).hom.app K)⟦(1 : ℤ)⟧' := by sorry
