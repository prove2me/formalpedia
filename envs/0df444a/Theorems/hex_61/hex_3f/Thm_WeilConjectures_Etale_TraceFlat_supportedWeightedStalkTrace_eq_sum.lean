-- Prove2me | Theorems.hex_61.hex_3f.Thm_WeilConjectures_Etale_TraceFlat_supportedWeightedStalkTrace_eq_sum
-- name    : WeilConjectures.Etale.TraceFlat.supportedWeightedStalkTrace_eq_sum
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T07:29:10.449077+00:00
-- url     : https://prove2.me/theorems/613f2f2f-6089-5700-a080-efd1b33fd578
-- title:
--   The supported weighted stalk trace as a weighted sum of components
-- statement:
--   Let $j:U\to P$ be an open immersion and $p:P\to Y$ finite (universe $0$); for an abelian sheaf $F$ on $Y_{ét}$ consider $j_!(p\circ j)^{*}F$ and the forget-support map $j_!(p\circ j)^{*}F\to p^{*}F$, with $p$ finite and a geometric point $s$ of $Y$ with algebraically closed field. The supported weighted stalk trace at $s$ is $\sum_tw(t)$ times the supported stalk component at $t$, over the fibre points $t$ of $p$, $w$ the fibre weights.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 6.2.4 and Proposition 6.2.5: trace for a weighted quasi-finite separated morphism; for $f$ finite with weights summing to $n$ over every geometric point, $F\to f_*f^*F\to F$ is multiplication by $n$, p. 272 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_92.hex_f3.Def_WeilConjectures_Etale_TraceFlatSupportStalk

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.TraceFlat
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
variable {U P Y : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j] (p : P ⟶ Y)
variable {K : Type} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Y)
  (F : SmallEtaleAbelianSheaf Y)
variable [IsFinite p]

theorem WeilConjectures.Etale.TraceFlat.supportedWeightedStalkTrace_eq_sum :
    supportedWeightedStalkTrace j p s F =
      ∑ᶠ t : FibPt p s, fibreWeight p s t • supportedStalkComponent j p s F t := by sorry
