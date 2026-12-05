-- Prove2me | Theorems.hex_54.hex_23.Thm_WeilConjectures_Etale_TraceFlat_fibreWeight_comp
-- name    : WeilConjectures.Etale.TraceFlat.fibreWeight_comp
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T14:20:41.145172+00:00
-- url     : https://prove2.me/theorems/542336b2-bc6e-512a-9fdf-e89c72002190
-- title:
--   Fibre weights are multiplicative for a composite with a flat first factor
-- statement:
--   For $f:X\to Y$ finite flat, $g:Y\to Z$ finite (universe $0$), a geometric point $s$ of $Z$ with algebraically closed field, a fibre point $t$ of $g$ over $s$ and a fibre point $w$ of $f$ over $t$, the weight of the corresponding fibre point of $g\circ f$ is the weight of $t$ times the weight of $w$.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 6.2.4 and Proposition 6.2.5: trace for a weighted quasi-finite separated morphism; for $f$ finite with weights summing to $n$ over every geometric point, $F\to f_*f^*F\to F$ is multiplication by $n$, p. 272 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ac.hex_cf.Def_WeilConjectures_Etale_TraceFlatCompositionSum

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.TraceFlat
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.TraceFlat.fibreWeight_comp {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsFinite f] [IsFinite g] [Flat f] {K : Type} [Field K] [IsAlgClosed K]
    (s : Spec (.of K) ⟶ Z) (t : FibPt g s) (w : FibPt f t.val) :
    fibreWeight (f ≫ g) s (fibPtCompEquiv f g s ⟨t, w⟩) =
      fibreWeight g s t * fibreWeight f t.val w := by sorry
