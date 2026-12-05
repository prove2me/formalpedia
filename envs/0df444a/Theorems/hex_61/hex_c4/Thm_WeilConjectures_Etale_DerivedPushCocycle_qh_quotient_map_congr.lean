-- Prove2me | Theorems.hex_61.hex_c4.Thm_WeilConjectures_Etale_DerivedPushCocycle_qh_quotient_map_congr
-- name    : WeilConjectures.Etale.DerivedPushCocycle.qh_quotient_map_congr
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:06:18.70318+00:00
-- url     : https://prove2.me/theorems/61c420ea-8b48-51a7-9b45-f7396cd72b83
-- title:
--   Equal maps of complexes give equal maps in the derived category
-- statement:
--   If $\varphi=\psi$ are maps of bounded below complexes, then their images in $D^+$ followed by the same map $t$ agree.
-- source:
--   Immediate; No published statement of this exact form was found in SGA 4, SGA 4½, Freitag–Kiehl or the Stacks Project; auxiliary lemma of this formalization. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
variable [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]

theorem WeilConjectures.Etale.DerivedPushCocycle.qh_quotient_map_congr {X Y : CochainComplex.Plus B} {Z : DerivedCategory.Plus B}
    {φ ψ : X ⟶ Y} (h : φ = ψ)
    (t : DerivedCategory.Plus.Qh.obj ((HomotopyCategory.Plus.quotient B).obj Y) ⟶ Z) :
    DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient B).map φ) ≫ t =
      DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient B).map ψ) ≫ t := by sorry
