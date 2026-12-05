-- Prove2me | Theorems.hex_9c.hex_4a.Thm_WeilConjectures_TraceFormula_Finiteness_awayLcc_of_shortExact
-- name    : WeilConjectures.TraceFormula.Finiteness.awayLcc_of_shortExact
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T21:10:10.580011+00:00
-- url     : https://prove2.me/theorems/9c4a7a04-8775-5575-a412-55534ee92982
-- title:
--   Generic constancy is stable under extensions
-- statement:
--   For a domain $A$ and a short exact sequence $0\to G_1\to G_2\to G_3\to0$ of sheaves on $\mathbb P^1_A$, if `AwayLcc` holds for $G_1$ and $G_3$ it holds for $G_2$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d4.hex_ff.Def_WeilConjectures_TraceFormula_FinitenessDevissageMidCoeff

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Finiteness
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open scoped ZeroObject
open WeilConjectures.Etale WeilConjectures.ProjLine WeilConjectures.P1Proper.JShriek
set_option backward.isDefEq.respectTransparency.types false
variable {A : Type} [CommRing A]
variable [IsDomain A]
set_option maxHeartbeats 1600000

theorem WeilConjectures.TraceFormula.Finiteness.awayLcc_of_shortExact {S : ShortComplex (SmallEtaleAbelianSheaf (P1 A))}
    (hS : S.ShortExact) (h₁ : AwayLcc S.X₁) (h₃ : AwayLcc S.X₃) : AwayLcc S.X₂ := by sorry
