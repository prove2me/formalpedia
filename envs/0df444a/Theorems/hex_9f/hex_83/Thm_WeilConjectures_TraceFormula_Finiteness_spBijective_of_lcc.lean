-- Prove2me | Theorems.hex_9f.hex_83.Thm_WeilConjectures_TraceFormula_Finiteness_spBijective_of_lcc
-- name    : WeilConjectures.TraceFormula.Finiteness.spBijective_of_lcc
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T09:09:56.484156+00:00
-- url     : https://prove2.me/theorems/9f836de4-f8e2-5fe1-8bd5-28e8146442d8
-- title:
--   Specialization maps of finite locally constant sheaves are bijective
-- statement:
--   For a finite locally constant abelian étale sheaf $F$ on a scheme $S$, every specialization map between geometric stalks of $F$ is bijective (`SpBijective F`).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 64.4 (tag 03RV), p. 101 (a sheaf is finite locally constant if and only if it is represented by a finite étale scheme). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_0e.hex_e5.Def_FiniteFields_Etale_FiniteLocalSystems
import Definitions.hex_8c.hex_24.Def_WeilConjectures_HigherDirectImage_SpBasic

open WeilConjectures
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.HigherDirectImage.Sp
universe u
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
variable {S X' : Scheme.{u}} (f : X' ⟶ S) [AlgebraicGeometry.Etale f]
  {Ω Ω' : Type u} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω']
  {s' : Spec (.of Ω) ⟶ X'} {t' : Spec (.of Ω') ⟶ X'}
  (α : Scheme.pointSmallEtale (t' ≫ f) ⟶ Scheme.pointSmallEtale (s' ≫ f))
variable {f α}

theorem WeilConjectures.TraceFormula.Finiteness.spBijective_of_lcc (F : SmallEtaleAbelianSheaf S) (hF : IsFiniteLocallyConstant F) :
    SpBijective F := by sorry
