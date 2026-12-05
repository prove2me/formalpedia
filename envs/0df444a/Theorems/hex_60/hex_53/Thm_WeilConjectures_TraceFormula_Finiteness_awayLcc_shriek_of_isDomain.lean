-- Prove2me | Theorems.hex_60.hex_53.Thm_WeilConjectures_TraceFormula_Finiteness_awayLcc_shriek_of_isDomain
-- name    : WeilConjectures.TraceFormula.Finiteness.awayLcc_shriek_of_isDomain
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T22:39:25.345307+00:00
-- url     : https://prove2.me/theorems/60533954-4cb6-534a-92ad-f1b584ee252d
-- title:
--   Generic constancy for an extension by zero over a domain
-- statement:
--   Assume `NormalizationFiniteHyp` and `RadicialSmoothHyp`. Here $\pi:\mathbb P^1_A\to\operatorname{Spec}A$, $i_0:D_0\to\mathbb P^1_A$ is a closed immersion finite étale over $A$, $j$ the inclusion of its complement, and `AwayLcc G` means that some $a\ne0$ makes every $R^q\pi_*G$ finite locally constant over $D(a)$. For $A$ a finitely generated domain over a perfect field and $L$ finite locally constant on the complement of $D_0$ with $nL=0$, $n$ invertible in $A$: `AwayLcc` $(j_!L)$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d4.hex_ff.Def_WeilConjectures_TraceFormula_FinitenessDevissageMidCoeff

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Finiteness
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

theorem WeilConjectures.TraceFormula.Finiteness.awayLcc_shriek_of_isDomain (hNF : NormalizationFiniteHyp) (hRS : RadicialSmoothHyp)
    (K : Type) [Field K] [PerfectField K] {A : Type} [CommRing A]
    [IsDomain A] [Algebra K A] [Algebra.FiniteType K A] {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A)
    [IsClosedImmersion i0] [IsFinite (i0 ≫ P1.π A)] [AlgebraicGeometry.Etale (i0 ≫ P1.π A)]
    (n : ℕ) (hn : IsUnit (n : A)) (L : SmallEtaleAbelianSheaf (openCompl i0).toScheme)
    (hL : IsFiniteLocallyConstant L) (hnL : n • 𝟙 L = 0) :
    AwayLcc ((shriek (jCompl i0)).obj L) := by sorry
