-- Prove2me | Theorems.hex_4f.hex_6a.Thm_WeilConjectures_Homological_baseChange_shift_core
-- name    : WeilConjectures.Homological.baseChange_shift_core
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T07:54:07.478418+00:00
-- url     : https://prove2.me/theorems/4f6a846a-7bd8-529c-bc0a-32c6966ed026
-- title:
--   Core identity: the derived base change map and the shift of single complexes
-- statement:
--   In the abstract setting, at $N[-i]$ written as $(N[-(i+1)])[1]$, the derived base change map is compatible with the shift steps `rfShift` of $RP$, $RP'$ and with the shift identifications of single complexes.
--   Abstract setting: adjunctions $L_1\dashv R_1$, $L_2\dashv R_2$ with exact left adjoints, additive $P$, $P'$ with right derived functors on $D^+$, and $\varepsilon:R_1P\cong P'R_2$; `exactLeftDerivedBaseChange` is the induced derived base change map $L_2^+\circ RP\to RP'\circ L_1^+$, and `baseChangeHomology … i k N` the induced map $L_2H^kRP(N[-i])\to H^kRP'(L_1N[-i])$.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, Proposition (3.7.2)(i), forms (a)–(d) of $\theta$, pp. 118–119; J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (1.5), pp. 21–22 ($\Delta$-functors, their composition and morphisms). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ef.hex_04.Def_WeilConjectures_Homological_ExactLeftDerivedBaseChange
import Definitions.hex_48.hex_79.Def_WeilConjectures_PoincareDuality_TraceFKExactSingleNat

open WeilConjectures
open WeilConjectures.Homological
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
open WeilConjectures.TraceFormula.Additivity (pullPlus rfShift)
open WeilConjectures.PoincareDuality.TraceFK (exactPlusSingleNatIso)
variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
  [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives D]
  {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C} {P : A ⥤ C} {P' : B ⥤ D}
  [L₁.Additive] [R₁.Additive] [L₂.Additive] [R₂.Additive] [P.Additive] [P'.Additive]
  [PreservesFiniteLimits L₁] [PreservesFiniteColimits L₁]
  [PreservesFiniteLimits L₂] [PreservesFiniteColimits L₂]
  [R₁.PreservesInjectiveObjects] [P'.PreservesInjectiveObjects]

theorem WeilConjectures.Homological.baseChange_shift_core (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (ε : R₁ ⋙ P ≅ P' ⋙ R₂) (i : ℤ)
    (N : A) :
    (pullPlus L₂).map (P.rightDerivedFunctorPlus.map
        (((DerivedCategory.Plus.singleFunctors A).shiftIso 1 i (i + 1) (by omega)).inv.app N)) ≫
      (pullPlus L₂).map ((rfShift P).app ((DerivedCategory.Plus.singleFunctor A (i + 1)).obj N)) ≫
      ((pullPlus L₂).commShiftIso (1 : ℤ)).hom.app
        (P.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor A (i + 1)).obj N)) ≫
      ((exactLeftDerivedBaseChange adj₁ adj₂ ε).app
          ((DerivedCategory.Plus.singleFunctor A (i + 1)).obj N) ≫
        P'.rightDerivedFunctorPlus.map ((exactPlusSingleNatIso L₁ (i + 1)).hom.app N))⟦(1 : ℤ)⟧' =
    (exactLeftDerivedBaseChange adj₁ adj₂ ε).app ((DerivedCategory.Plus.singleFunctor A i).obj N) ≫
      P'.rightDerivedFunctorPlus.map ((exactPlusSingleNatIso L₁ i).hom.app N) ≫
      P'.rightDerivedFunctorPlus.map
        (((DerivedCategory.Plus.singleFunctors B).shiftIso 1 i (i + 1) (by omega)).inv.app (L₁.obj N)) ≫
      (rfShift P').app ((DerivedCategory.Plus.singleFunctor B (i + 1)).obj (L₁.obj N)) := by sorry
