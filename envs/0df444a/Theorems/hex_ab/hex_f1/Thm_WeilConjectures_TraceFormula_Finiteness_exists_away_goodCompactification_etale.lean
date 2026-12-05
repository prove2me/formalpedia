-- Prove2me | Theorems.hex_ab.hex_f1.Thm_WeilConjectures_TraceFormula_Finiteness_exists_away_goodCompactification_etale
-- name    : WeilConjectures.TraceFormula.Finiteness.exists_away_goodCompactification_etale
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T20:46:34.379157+00:00
-- url     : https://prove2.me/theorems/abf10850-1264-5bff-9c08-7649846a7ae7
-- title:
--   Shrinking a good compactification to make global sections étale
-- statement:
--   Under `NormalizationFiniteHyp`, for $p$ étale, radicial data `R` over $A_a$ ($a\ne0$, $A'$ noetherian) and a good compactification over $A'$, there is $c$ nonzero in $A'$ such that the compactification over $A'_c$ is good and its global sections are étale over $A'_c$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c7.hex_03.Def_WeilConjectures_TraceFormula_FinitenessFiniteGeneric
import Definitions.hex_8a.hex_c9.Def_WeilConjectures_TraceFormula_FinitenessNormalRadLoc

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Finiteness
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct
open WeilConjectures.Etale WeilConjectures.ProjLine
set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K] {A : Type} [CommRing A] [IsDomain A] [Algebra K A]
  {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A) [IsClosedImmersion i0] {U' : Scheme.{0}}
  (p : U' ⟶ (openCompl i0).toScheme) [IsFinite p]
set_option maxHeartbeats 1600000

theorem WeilConjectures.TraceFormula.Finiteness.exists_away_goodCompactification_etale (hNF : NormalizationFiniteHyp) [Etale p]
    [Algebra.FiniteType K A] {a : A} (ha : a ≠ 0) (R : RadicialData K A a)
    [IsNoetherianRing R.A'] (hG : GoodCompactification i0 p R.A') :
    ∃ (c : A) (_ : algebraMap A R.A' c ≠ 0),
      GoodCompactification i0 p (R.A'c c) ∧
      letI := ((Scheme.ΓSpecIso (.of (R.A'c c))).inv ≫ (hB i0 p (R.A'c c)).appTop).hom.toAlgebra
      Algebra.Etale (R.A'c c) Γ(XB i0 p (R.A'c c), ⊤) := by sorry
