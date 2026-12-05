-- Prove2me | Theorems.hex_4a.hex_11.Thm_WeilConjectures_TraceFormula_Finiteness_awayLcc_shriek
-- name    : WeilConjectures.TraceFormula.Finiteness.awayLcc_shriek
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T22:39:24.164067+00:00
-- url     : https://prove2.me/theorems/4a11a146-6bef-572a-8f50-7b2ede8d144d
-- title:
--   Generic constancy of the higher direct images of an extension by zero
-- statement:
--   Assume `NormalizationFiniteHyp` and `RadicialSmoothHyp`. Let $K$ be perfect, $A$ a finitely generated $K$-domain, integrally closed, $i_0:D_0\to\mathbb P^1_A$ a closed immersion finite étale over $A$, and $L$ finite locally constant on the complement, killed by $n$ invertible in $A$. Then `AwayLcc` $(j_!L)$: there is $a\ne0$ such that every $R^q\pi_*(j_!L)$ is finite locally constant over $D(a)$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d4.hex_ff.Def_WeilConjectures_TraceFormula_FinitenessDevissageMidCoeff

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Finiteness
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine WeilConjectures.P1Proper.JShriek WeilConjectures.HigherDirectImage.Sp
set_option backward.isDefEq.respectTransparency.types false
variable {A : Type} [CommRing A] {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A) [IsClosedImmersion i0]
  (n : ℕ)
variable [IsDomain A] [IsIntegrallyClosed A]
variable (hNF : NormalizationFiniteHyp) (hRS : RadicialSmoothHyp)
  (K : Type) [Field K] [PerfectField K] [Algebra K A] [Algebra.FiniteType K A]
  [IsFinite (i0 ≫ P1.π A)] [AlgebraicGeometry.Etale (i0 ≫ P1.π A)] (hn : IsUnit (n : A))
include hNF hRS K hn

theorem WeilConjectures.TraceFormula.Finiteness.awayLcc_shriek (L : SmallEtaleAbelianSheaf (openCompl i0).toScheme)
    (hL : IsFiniteLocallyConstant L) (hnL : n • 𝟙 L = 0) :
    AwayLcc ((shriek (jCompl i0)).obj L) := by sorry
