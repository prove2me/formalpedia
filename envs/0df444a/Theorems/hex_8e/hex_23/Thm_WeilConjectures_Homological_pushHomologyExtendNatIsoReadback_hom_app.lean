-- Prove2me | Theorems.hex_8e.hex_23.Thm_WeilConjectures_Homological_pushHomologyExtendNatIsoReadback_hom_app
-- name    : WeilConjectures.Homological.pushHomologyExtendNatIsoReadback_hom_app
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T21:19:27.14517+00:00
-- url     : https://prove2.me/theorems/8e23f947-32c8-580d-856d-0d816a469e66
-- title:
--   Components of the cohomology of an extended pushed complex
-- statement:
--   For an additive $F$, $n$ and $M$ indexed by $\mathbb N$, the identification `pushHomologyExtendNatIsoReadback F n` at $M$ is $H^n$ of the extension comparison followed by the identification of $H^n$ of the extension.
-- source:
--   No published statement of this exact form was found in SGA 4, SGA 4½, Freitag–Kiehl or the Stacks Project; auxiliary lemma of this formalization. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_21.hex_48.Def_WeilConjectures_PoincareDuality_TraceFKDerivedPushReadbackNat

open WeilConjectures WeilConjectures.TraceFormula
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open WeilConjectures.TraceFormula.Proj (extendMapG)
open WeilConjectures.PoincareDuality.TraceFK (pushHomologyExtendNatIsoReadback)
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

theorem WeilConjectures.Homological.pushHomologyExtendNatIsoReadback_hom_app (F : C ⥤ D) [F.Additive] (n : ℕ)
    (M : CochainComplex C ℕ) :
    (pushHomologyExtendNatIsoReadback F n).hom.app M =
      HomologicalComplex.homologyMap
          (extendMapG F ComplexShape.embeddingUpNat (𝟙 ((F.mapHomologicalComplex _).obj M)))
          (n : ℤ) ≫
        (((F.mapHomologicalComplex _).obj M).extendHomologyIso ComplexShape.embeddingUpNat
          (j := n) (j' := (n : ℤ)) rfl).hom := by sorry
