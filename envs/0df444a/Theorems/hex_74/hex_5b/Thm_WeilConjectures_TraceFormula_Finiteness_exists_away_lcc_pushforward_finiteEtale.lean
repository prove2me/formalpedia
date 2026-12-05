-- Prove2me | Theorems.hex_74.hex_5b.Thm_WeilConjectures_TraceFormula_Finiteness_exists_away_lcc_pushforward_finiteEtale
-- name    : WeilConjectures.TraceFormula.Finiteness.exists_away_lcc_pushforward_finiteEtale
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T21:00:59.770037+00:00
-- url     : https://prove2.me/theorems/745bbedd-aa03-5666-b7c9-7ffac0b6e9ca
-- title:
--   Generic local constancy of a finite étale pushforward
-- statement:
--   Let $K$ be perfect, $B$ a finitely generated $K$-domain, $g:Z\to\operatorname{Spec}B$ finite étale and $H$ constructible torsion on $Z$. There is $b\ne0$ with $g_*H$ finite locally constant over $D(b)$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_cc.hex_d2.Def_WeilConjectures_TraceFormula_FinitenessDevissageMid

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Finiteness
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine WeilConjectures.P1Proper.JShriek
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

theorem WeilConjectures.TraceFormula.Finiteness.exists_away_lcc_pushforward_finiteEtale (K : Type) [Field K] [PerfectField K]
    {B : Type} [CommRing B] [IsDomain B] [Algebra K B] [Algebra.FiniteType K B]
    {Z : Scheme.{0}} (g : Z ⟶ Spec (.of B)) [IsFinite g] [AlgebraicGeometry.Etale g]
    {H : SmallEtaleAbelianSheaf Z} (hH : IsConstructibleTorsion H) :
    ∃ b : B, b ≠ 0 ∧ IsFiniteLocallyConstant ((smallEtalePullback (ιAway b)).obj
      ((smallEtalePushforward g).obj H)) := by sorry
