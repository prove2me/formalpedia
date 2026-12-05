-- Prove2me | Theorems.hex_b1.hex_75.Thm_WeilConjectures_TraceFormula_Finiteness_exists_frame_of_iso
-- name    : WeilConjectures.TraceFormula.Finiteness.exists_frame_of_iso
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T05:22:00.434878+00:00
-- url     : https://prove2.me/theorems/b1756ad2-e19b-5725-9540-3783d8dc6556
-- title:
--   A trivialization gives a frame
-- statement:
--   For an étale $U$ and an isomorphism of $L|_U$ with the locally constant sheaf with value $A_0$, there is a frame of $L$ over $U$ with values in $A_0$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 64.4 (tag 03RV), p. 101 (a sheaf is finite locally constant if and only if it is represented by a finite étale scheme). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a8.hex_0e.Def_WeilConjectures_TraceFormula_FinitenessCoverConv

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Finiteness
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.LocConstU
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
universe u
variable {X : Scheme.{u}} {L : SmallEtaleAbelianSheaf X}

theorem WeilConjectures.TraceFormula.Finiteness.exists_frame_of_iso {A₀ : Type u} [AddCommGroup A₀] (U : X.Etale)
    (χ : (restr U.hom).obj L ≅ LC (X := U.left) (abOf A₀)) :
    ∃ f : A₀ →+ Γs L U, IsFrame f := by sorry
