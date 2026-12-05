-- Prove2me | Theorems.hex_4d.hex_f4.Thm_WeilConjectures_Homological_mapHomologyIso_inv_extendMapG_extendHomologyIso
-- name    : WeilConjectures.Homological.mapHomologyIso_inv_extendMapG_extendHomologyIso
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T05:21:51.605671+00:00
-- url     : https://prove2.me/theorems/4df45530-822b-5635-9db7-3b21b162a632
-- title:
--   Cohomology of an extended complex under an exact functor
-- statement:
--   For an exact $F$, a complex $N$ indexed by $\mathbb N$ and $n$, the identifications of $H^n$ of the extension to $\mathbb Z$ with $H^n(N)$, before and after applying $F$, are compatible with $H^nF\cong FH^n$.
-- source:
--   No published statement of this exact form was found in SGA 4, SGA 4½, Freitag–Kiehl or the Stacks Project; auxiliary lemma of this formalization. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1c.hex_66.Def_WeilConjectures_TraceFormula_ExactFunctorExtClass
import Definitions.hex_08.hex_3e.Def_WeilConjectures_TraceFormula_FinitenessDevissageMidLeray

open WeilConjectures WeilConjectures.TraceFormula
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open WeilConjectures.TraceFormula.Proj (extendMapG)
open WeilConjectures.TraceFormula.Finiteness (homologyMapExactIso)
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

theorem WeilConjectures.Homological.mapHomologyIso_inv_extendMapG_extendHomologyIso (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] (N : CochainComplex C ℕ) (n : ℕ) :
    ((HomologicalComplex.sc (N.extend ComplexShape.embeddingUpNat) (n : ℤ)).mapHomologyIso F).inv ≫
        HomologicalComplex.homologyMap
          (extendMapG F ComplexShape.embeddingUpNat (𝟙 ((F.mapHomologicalComplex _).obj N)))
          (n : ℤ) ≫
        (((F.mapHomologicalComplex _).obj N).extendHomologyIso ComplexShape.embeddingUpNat
          (j := n) (j' := (n : ℤ)) rfl).hom =
      F.map ((N.extendHomologyIso ComplexShape.embeddingUpNat (j := n) (j' := (n : ℤ)) rfl).hom) ≫
        (homologyMapExactIso F N n).inv := by sorry
