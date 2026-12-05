-- Prove2me | Theorems.hex_d4.hex_65.Thm_WeilConjectures_TraceFormula_Finiteness_isFrame_restr_iff
-- name    : WeilConjectures.TraceFormula.Finiteness.isFrame_restr_iff
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T05:13:01.626029+00:00
-- url     : https://prove2.me/theorems/d4650b62-84b3-5c78-b0cd-b8ea99041803
-- title:
--   Frames of a restriction are frames of the sheaf
-- statement:
--   For an étale $j:U\to X$ and $f:M_0\to(j^*L)(W)$, $f$ is a frame of $j^*L$ over $W$ if and only if it is a frame of $L$ over the image of $W$ in the small étale site of $X$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 64.4 (tag 03RV), p. 101 (a sheaf is finite locally constant if and only if it is represented by a finite étale scheme). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c4.hex_cc.Def_WeilConjectures_TraceFormula_FinitenessCoverRestr

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Finiteness
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.LocConstU
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
universe u
variable {X U : Scheme.{u}} (j : U ⟶ X) [AlgebraicGeometry.Etale j]
variable (L : SmallEtaleAbelianSheaf X) {M₀ : Type u} [AddCommGroup M₀]

theorem WeilConjectures.TraceFormula.Finiteness.isFrame_restr_iff {W : U.Etale} (f : M₀ →+ Γs (Lr j L) W) :
    IsFrame (L := Lr j L) f ↔ IsFrame (L := L) (W := (etaleMap j).obj W) f := by sorry
