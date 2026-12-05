-- Prove2me | Theorems.hex_9b.hex_84.Thm_WeilConjectures_TraceFormula_Glue_canonicalBC_identity_closedPoint_isIso
-- name    : WeilConjectures.TraceFormula.Glue.canonicalBC_identity_closedPoint_isIso
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T05:06:41.028988+00:00
-- url     : https://prove2.me/theorems/9b84e225-f2c8-594c-88b9-63b071dd11d5
-- title:
--   The closed fibre of the strict henselization of a separably closed field
-- statement:
--   For a separably closed field $\kappa$, the inclusion of the closed point into the spectrum of the strict henselization of $\operatorname{Spec}\kappa$ at the identity is an isomorphism.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_7a.hex_17.Def_WeilConjectures_Etale_HenselianSpecSections
import Definitions.hex_ed.hex_a2.Def_WeilConjectures_Etale_StrictHenselization

open WeilConjectures
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

theorem WeilConjectures.TraceFormula.Glue.canonicalBC_identity_closedPoint_isIso (κ : Type) [Field κ] [IsSepClosed κ] :
    IsIso (HenselPair.specMk (IsLocalRing.maximalIdeal (OSh (𝟙 (Spec (.of κ)))))) := by sorry
