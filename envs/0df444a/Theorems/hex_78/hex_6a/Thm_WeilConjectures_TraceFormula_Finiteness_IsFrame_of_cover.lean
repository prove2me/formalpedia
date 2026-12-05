-- Prove2me | Theorems.hex_78.hex_6a.Thm_WeilConjectures_TraceFormula_Finiteness_IsFrame_of_cover
-- name    : WeilConjectures.TraceFormula.Finiteness.IsFrame.of_cover
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T05:10:08.564819+00:00
-- url     : https://prove2.me/theorems/786ad8cf-fa74-5002-a093-02713687034a
-- title:
--   Being a frame is local
-- statement:
--   Let $f:M_0\to L(W)$ and $(g_i:Z_i\to W)$ a family of étale maps jointly surjective onto $W$. If each restriction of $f$ along $g_i$ is a frame, then $f$ is a frame.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 64.4 (tag 03RV), p. 101 (a sheaf is finite locally constant if and only if it is represented by a finite étale scheme). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a7.hex_73.Def_WeilConjectures_TraceFormula_FinitenessCoverFrame

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Finiteness
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.LocConstU
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
universe u
variable {X : Scheme.{u}}
variable {M₀ : Type u} [AddCommGroup M₀]
variable {L : SmallEtaleAbelianSheaf X} {W : X.Etale}

theorem WeilConjectures.TraceFormula.Finiteness.IsFrame.of_cover (f : M₀ →+ Γs L W) {ι : Type*} {Z : ι → X.Etale} (g : ∀ i, Z i ⟶ W)
    (hcov : ∀ w : W.left, ∃ i, w ∈ Set.range (g i).left) (hf : ∀ i, IsFrame (frRes f (g i))) :
    IsFrame f := by sorry
