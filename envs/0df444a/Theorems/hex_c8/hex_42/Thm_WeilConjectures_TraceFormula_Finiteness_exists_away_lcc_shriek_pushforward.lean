-- Prove2me | Theorems.hex_c8.hex_42.Thm_WeilConjectures_TraceFormula_Finiteness_exists_away_lcc_shriek_pushforward
-- name    : WeilConjectures.TraceFormula.Finiteness.exists_away_lcc_shriek_pushforward
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T22:39:28.198299+00:00
-- url     : https://prove2.me/theorems/c842cfda-9eab-5f6f-9c76-2737afca2f1a
-- title:
--   Generic constancy for a pushed-forward constant sheaf
-- statement:
--   Assume `NormalizationFiniteHyp` and `RadicialSmoothHyp`. Let $K$ be perfect, $A$ a finitely generated $K$-domain, $i_0:D_0\to\mathbb P^1_A$ closed, finite étale over $A$, $p:U'\to\mathbb P^1_A\setminus D_0$ finite étale with $U'$ integral, and $n\ne0$ invertible in $A$. There is $a\ne0$ such that every $R^q\pi_*(j_!p_*\mathbb Z/n)$ is finite locally constant over $D(a)$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_cc.hex_d2.Def_WeilConjectures_TraceFormula_FinitenessDevissageMid

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Finiteness
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine WeilConjectures.P1Proper.ElemFib
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.TraceFormula.Finiteness.exists_away_lcc_shriek_pushforward (hNF : NormalizationFiniteHyp)
    (hRS : RadicialSmoothHyp) (K : Type) [Field K] [PerfectField K]
    (A : Type) [CommRing A] [IsDomain A] [Algebra K A] [Algebra.FiniteType K A]
    {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A) [IsClosedImmersion i0] [IsFinite (i0 ≫ P1.π A)]
    [AlgebraicGeometry.Etale (i0 ≫ P1.π A)] {U' : Scheme.{0}} (p : U' ⟶ (openCompl i0).toScheme)
    [IsFinite p] [AlgebraicGeometry.Etale p] [AlgebraicGeometry.IsIntegral U']
    (n : ℕ) [NeZero n] (hn : IsUnit (n : A)) :
    ∃ a : A, a ≠ 0 ∧ ∀ q, IsFiniteLocallyConstant ((smallEtalePullback (ιAway a)).obj
      ((higherDirectImage (P1.π A) q).obj
        ((shriek (jCompl i0)).obj ((smallEtalePushforward p).obj
          (const U' (TorsionColim.zmodAb.{0} n)))))) := by sorry
