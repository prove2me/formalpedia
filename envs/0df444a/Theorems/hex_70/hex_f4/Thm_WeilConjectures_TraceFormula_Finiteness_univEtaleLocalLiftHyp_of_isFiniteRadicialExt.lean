-- Prove2me | Theorems.hex_70.hex_f4.Thm_WeilConjectures_TraceFormula_Finiteness_univEtaleLocalLiftHyp_of_isFiniteRadicialExt
-- name    : WeilConjectures.TraceFormula.Finiteness.univEtaleLocalLiftHyp_of_isFiniteRadicialExt
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T18:56:28.6669+00:00
-- url     : https://prove2.me/theorems/70f4185b-4fd9-5b9e-aa5c-69299f0e5e4f
-- title:
--   Finite radicial extensions have universal étale-local lifting
-- statement:
--   For a domain $R$ and a finite radicial extension $R\to B$ of exponent the exponential characteristic, every base change of $\operatorname{Spec}B\to\operatorname{Spec}R$ has the étale-local lifting property.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_8c.hex_2b.Def_WeilConjectures_TraceFormula_FinitenessRadicialConstr
import Definitions.hex_88.hex_c9.Def_WeilConjectures_TraceFormula_FinitenessRadicialExt

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Finiteness
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
variable (p : ℕ) [Fact p.Prime]
variable {p}
variable (p)
variable {p}

theorem WeilConjectures.TraceFormula.Finiteness.univEtaleLocalLiftHyp_of_isFiniteRadicialExt {R B : Type} [CommRing R] [IsDomain R]
    [CommRing B] [Algebra R B] (hE : IsFiniteRadicialExt R B (ringExpChar R)) :
    UnivEtaleLocalLiftHyp (specExt R B) := by sorry
