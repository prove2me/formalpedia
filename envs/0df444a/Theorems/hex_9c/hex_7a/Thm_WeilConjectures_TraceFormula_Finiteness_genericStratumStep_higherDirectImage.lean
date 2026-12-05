-- Prove2me | Theorems.hex_9c.hex_7a.Thm_WeilConjectures_TraceFormula_Finiteness_genericStratumStep_higherDirectImage
-- name    : WeilConjectures.TraceFormula.Finiteness.genericStratumStep_higherDirectImage
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T22:39:23.772202+00:00
-- url     : https://prove2.me/theorems/9c7ac77a-8753-516c-8deb-226fdea2e28b
-- title:
--   The generic stratum step for higher direct images of the projective line
-- statement:
--   Let $K$ be perfect, $A$ of finite type over $K$ and $F$ constructible torsion on $\mathbb P^1_A$ with $nF=0$, $n$ invertible in $A$. For every $q$, `GenericStratumStep` $(R^q\pi_*F)$ holds.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_bb.hex_12.Def_WeilConjectures_Etale_HigherDirectImageComplement
import Definitions.hex_7f.hex_82.Def_WeilConjectures_ProjectiveLine
import Definitions.hex_7f.hex_15.Def_WeilConjectures_TraceFormula_FinitenessFiniteNoeth

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Finiteness
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
set_option backward.isDefEq.respectTransparency.types false
variable (K : Type) [Field K] [PerfectField K] {A : Type} [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {F : SmallEtaleAbelianSheaf (P1 A)} (hF : IsConstructibleTorsion F)
  (n : ℕ) (hn : IsUnit (n : A)) (hnF : n • 𝟙 F = 0)
include K hF hn hnF
set_option maxHeartbeats 1600000

theorem WeilConjectures.TraceFormula.Finiteness.genericStratumStep_higherDirectImage (q : ℕ) :
    GenericStratumStep ((higherDirectImage (P1.π A) q).obj F) := by sorry
