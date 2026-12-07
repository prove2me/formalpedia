-- Prove2me | Theorems.hex_bd.hex_e0.Thm_WeilConjectures_Homological_singleHomology_shift
-- name    : WeilConjectures.Homological.singleHomology_shift
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T04:26:46.551676+00:00
-- url     : https://prove2.me/theorems/bde06e2d-7b1c-5dc6-9ac0-ed0d83ca3eeb
-- title:
--   The identification $H^nS_n\cong\mathrm{id}$ commutes with shifts in $D^+$
-- statement:
--   The statement of `singleFunctorCompHomologyFunctorIso_shift` in the bounded below derived category $D^+(\mathcal A)$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 1.1, p. 162. J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (1.5), pp. 21–22 ($\Delta$-functors, their composition and morphisms). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_5d.hex_d7.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeReadbackNat

open WeilConjectures
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open private WeilConjectures.PoincareDuality.TraceFK.singleHomology from Definitions.hex_5d.hex_d7.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeReadbackNat
local notation "sH" => WeilConjectures.PoincareDuality.TraceFK.singleHomology
variable {C : Type*} [Category* C] [Abelian C]

theorem WeilConjectures.Homological.singleHomology_shift {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A] (n : ℤ) (W : A) :
    (DerivedCategory.Plus.homologyFunctor A n).map
        (((DerivedCategory.Plus.singleFunctors A).shiftIso 1 n (n + 1) (by omega)).hom.app W) ≫
      (sH n : _ ≅ 𝟭 A).hom.app W =
    ((DerivedCategory.Plus.homologyFunctor A 0).shiftIso 1 n (n + 1) (by omega)).hom.app
        ((DerivedCategory.Plus.singleFunctor A (n + 1)).obj W) ≫
      (sH (n + 1) : _ ≅ 𝟭 A).hom.app W := by sorry
