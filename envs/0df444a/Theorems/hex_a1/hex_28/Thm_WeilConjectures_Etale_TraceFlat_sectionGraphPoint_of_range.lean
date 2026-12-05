-- Prove2me | Theorems.hex_a1.hex_28.Thm_WeilConjectures_Etale_TraceFlat_sectionGraphPoint_of_range
-- name    : WeilConjectures.Etale.TraceFlat.sectionGraphPoint_of_range
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T05:38:52.554498+00:00
-- url     : https://prove2.me/theorems/a1287718-b1f0-5deb-a545-69f9fe860335
-- title:
--   A fibre point in the image of a section is the graph point
-- statement:
--   Let $d:V\to P$ be open and closed with $p\circ d=\mathrm{id}_V$ (universe $0$) and $u$ a geometric point of $V$ with algebraically closed field. A fibre point $t$ of $p$ over $u$ whose image lies in $d(V)$ equals $d\circ u$.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_78.hex_5c.Def_WeilConjectures_Etale_TraceFlatShriekFiniteCalc

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.TraceFlat
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
variable {V C X : Scheme.{0}} (a : V ⟶ C) [IsOpenImmersion a] (f : C ⟶ X) [IsFinite f]
  [Etale (a ≫ f)] {K : Type} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ X)

theorem WeilConjectures.Etale.TraceFlat.sectionGraphPoint_of_range {V P : Scheme.{0}}
    (d : V ⟶ P) [IsOpenImmersion d] [IsClosedImmersion d]
    (p : P ⟶ V) (hd : d ≫ p = 𝟙 V) {K : Type} [Field K] [IsAlgClosed K]
    (u : Spec (.of K) ⟶ V) (t : FibPt p u) (ht : t.val default ∈ Set.range d) :
    t = sectionGraphPoint u d p hd := by sorry
