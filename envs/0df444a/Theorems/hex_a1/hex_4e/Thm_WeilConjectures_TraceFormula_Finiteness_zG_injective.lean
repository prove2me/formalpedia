-- Prove2me | Theorems.hex_a1.hex_4e.Thm_WeilConjectures_TraceFormula_Finiteness_zG_injective
-- name    : WeilConjectures.TraceFormula.Finiteness.zG_injective
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T09:21:58.986836+00:00
-- url     : https://prove2.me/theorems/a14e8a5e-3bbc-5f4f-baef-db543e5273ae
-- title:
--   The glued frame detects maps
-- statement:
--   For $L$ locally framed with values in a finite $M_0$, two maps $t_1,t_2:W\to$ `PG` from an étale $W$ with the same restriction of `zG` are equal.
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

theorem WeilConjectures.TraceFormula.Finiteness.zG_injective {W : X.Etale} (t₁ t₂ : W ⟶ PG hL) (h : frRes (zG hL) t₁ = frRes (zG hL) t₂) :
    t₁ = t₂ := by sorry
