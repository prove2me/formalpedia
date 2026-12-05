-- Prove2me | Theorems.hex_6f.hex_26.Thm_WeilConjectures_TraceFormula_Finiteness_exists_etale_quotient_chart
-- name    : WeilConjectures.TraceFormula.Finiteness.exists_etale_quotient_chart
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T21:45:30.984209+00:00
-- url     : https://prove2.me/theorems/6f26524c-2f33-5233-ac4c-c6985794c296
-- title:
--   Étale localizations of the boundary over the generic point
-- statement:
--   Let $R'$ be a domain with fraction field $K'$, $N$ an $R'[X]$-algebra, $g\in R'[X]$ with the generic boundary quotient $(K'[X]\otimes N)/$`genBoundary g` formally étale over $K'$, and $J=\sqrt{(g)}\subset N$. For every prime $y$ of $N/J$ lying over $0$ in $R'$ there is $r\notin y$ with $(N/J)_r$ étale over $R'$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4a.hex_a6.Def_WeilConjectures_TraceFormula_FinitenessRadGenAssembly

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Finiteness
open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct
open WeilConjectures.Etale WeilConjectures.ProjLine
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] Polynomial.algebra
variable {R' K' N : Type} [CommRing R'] [IsDomain R'] [IsNoetherianRing R'] [Field K']
  [Algebra R' K'] [IsFractionRing R' K'] [CommRing N] [Algebra R'[X] N] [Algebra R' N]
  [IsScalarTower R' R'[X] N] [Algebra.FiniteType R' N]

theorem WeilConjectures.TraceFormula.Finiteness.exists_etale_quotient_chart (g : R'[X])
    (het : Algebra.FormallyEtale K' ((K'[X] ⊗[R'[X]] N) ⧸ genBoundary K' g))
    (J : Ideal N) (hJ0 : J = (Ideal.span {algebraMap R'[X] N g}).radical)
    (y : Ideal (N ⧸ J)) [y.IsPrime] (hy : y.comap (algebraMap R' (N ⧸ J)) = ⊥) :
    ∃ r ∉ y, Algebra.Etale R' (Localization.Away r) := by sorry
