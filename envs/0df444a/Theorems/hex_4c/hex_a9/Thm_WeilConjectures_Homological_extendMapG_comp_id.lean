-- Prove2me | Theorems.hex_4c.hex_a9.Thm_WeilConjectures_Homological_extendMapG_comp_id
-- name    : WeilConjectures.Homological.extendMapG_comp_id
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T03:25:25.197728+00:00
-- url     : https://prove2.me/theorems/4ca9ef0f-dbb6-5ba1-8ced-0b22e54091de
-- title:
--   Extension of complexes from $\mathbb N$ to $\mathbb Z$ is compatible with composition of functors
-- statement:
--   For additive $F$, $G$ and a complex $M$ indexed by $\mathbb N$, the comparison map for $FG$ between applying the functor and extending to $\mathbb Z$ is the composite of those for $F$ and $G$.
-- source:
--   No published statement of this exact form was found in SGA 4, SGA 4½, Freitag–Kiehl or the Stacks Project; auxiliary lemma of this formalization. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1c.hex_66.Def_WeilConjectures_TraceFormula_ExactFunctorExtClass

open WeilConjectures WeilConjectures.TraceFormula
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open WeilConjectures.TraceFormula.Proj (extendMapG)
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

theorem WeilConjectures.Homological.extendMapG_comp_id {E : Type*} [Category* E] [Abelian E] (F : C ⥤ D) (G : D ⥤ E)
    [F.Additive] [G.Additive] (M : CochainComplex C ℕ) :
    extendMapG (F ⋙ G) ComplexShape.embeddingUpNat
        (𝟙 ((G.mapHomologicalComplex _).obj ((F.mapHomologicalComplex _).obj M))) =
      (G.mapHomologicalComplex _).map
          (extendMapG F ComplexShape.embeddingUpNat (𝟙 ((F.mapHomologicalComplex _).obj M))) ≫
        extendMapG G ComplexShape.embeddingUpNat
          (𝟙 ((G.mapHomologicalComplex _).obj ((F.mapHomologicalComplex _).obj M))) := by sorry
