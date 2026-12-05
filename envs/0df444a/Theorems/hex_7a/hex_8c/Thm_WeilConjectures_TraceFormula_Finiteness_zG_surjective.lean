-- Prove2me | Theorems.hex_7a.hex_8c.Thm_WeilConjectures_TraceFormula_Finiteness_zG_surjective
-- name    : WeilConjectures.TraceFormula.Finiteness.zG_surjective
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T09:21:52.77603+00:00
-- url     : https://prove2.me/theorems/7a8c6d3e-02c5-5c7a-86de-8d96fef51633
-- title:
--   Every frame is a restriction of the glued frame
-- statement:
--   For $L$ locally framed with values in a finite $M_0$, every frame $f$ of $L$ over an étale $W$ is the restriction of `zG` along some map $W\to$ `PG`.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 64.4 (tag 03RV), p. 101 (a sheaf is finite locally constant if and only if it is represented by a finite étale scheme). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_08.hex_5c.Def_WeilConjectures_TraceFormula_FinitenessCoverAffineHeavy
import Definitions.hex_d7.hex_66.Def_WeilConjectures_TraceFormula_FinitenessCoverGlue2Heavy1
import Definitions.hex_de.hex_d5.Def_WeilConjectures_TraceFormula_FinitenessCoverRelHeavy
import Mathlib

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Finiteness
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.Torsor WeilConjectures.Etale.LocConstU
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
universe u
variable {X : Scheme.{u}} {L : SmallEtaleAbelianSheaf X} {M₀ : Type u} [AddCommGroup M₀]
  [Finite M₀] (hL : LocFramed L M₀)

theorem WeilConjectures.TraceFormula.Finiteness.zG_surjective {W : X.Etale} (f : M₀ →+ Γs L W) (hf : IsFrame f) :
    ∃ t : W ⟶ PG hL, frRes (zG hL) t = f := by sorry
