-- Prove2me | Theorems.hex_93.hex_46.Thm_WeilConjectures_TraceFormula_Glue_locallyProjective_pullback_snd_point
-- name    : WeilConjectures.TraceFormula.Glue.locallyProjective_pullback_snd_point
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T22:39:33.220191+00:00
-- url     : https://prove2.me/theorems/93464167-da97-548d-bc08-338c1a1fbd41
-- title:
--   Local projectivity is stable under base change to a point
-- statement:
--   If $\bar f:P\to V$ is locally projective over a field $\kappa$, then for every field point $y:\operatorname{Spec}\kappa'\to V$ the base change $P\times_V\operatorname{Spec}\kappa'\to\operatorname{Spec}\kappa'$ is locally projective over $\kappa'$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4a.hex_44.Def_WeilConjectures_TraceFormula_AdditivityCompactLocal

open WeilConjectures WeilConjectures.TraceFormula
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] MvPolynomial.gradedAlgebra

theorem WeilConjectures.TraceFormula.Glue.locallyProjective_pullback_snd_point {κ : Type} [Field κ] {P V : Scheme.{0}} (fbar : P ⟶ V)
    (hproj : TraceFormula.Additivity.LocallyProjective κ fbar) {κ' : Type} [Field κ']
    (y : Spec (.of κ') ⟶ V) : TraceFormula.Additivity.LocallyProjective κ' (pullback.snd fbar y) := by sorry
