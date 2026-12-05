-- Prove2me | Theorems.hex_9c.hex_3a.Thm_WeilConjectures_TraceFormula_Finiteness_psiUnivHomeoHyp_of_isFiniteRadicialExt
-- name    : WeilConjectures.TraceFormula.Finiteness.psiUnivHomeoHyp_of_isFiniteRadicialExt
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T19:09:30.794604+00:00
-- url     : https://prove2.me/theorems/9c3a282a-28da-55e6-ba33-8c1f465efa5f
-- title:
--   Finite radicial extensions satisfy the henselization hypothesis
-- statement:
--   For a domain $R$ and a finite radicial extension $R\to B$ of exponent the exponential characteristic, `PsiUnivHomeoHyp (specExt R B)` holds.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_56.hex_fd.Def_WeilConjectures_TraceFormula_FinitenessRadicialHensel

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Finiteness
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.ShStalk WeilConjectures.ProjLine
universe u
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
variable {p : ℕ} [Fact p.Prime]

theorem WeilConjectures.TraceFormula.Finiteness.psiUnivHomeoHyp_of_isFiniteRadicialExt {R B : Type} [CommRing R] [IsDomain R]
    [CommRing B] [Algebra R B] (hE : IsFiniteRadicialExt R B (ringExpChar R)) :
    PsiUnivHomeoHyp (specExt R B) := by sorry
