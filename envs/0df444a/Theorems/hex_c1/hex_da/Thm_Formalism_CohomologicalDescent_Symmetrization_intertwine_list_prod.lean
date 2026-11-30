-- Prove2me | Theorems.hex_c1.hex_da.Thm_Formalism_CohomologicalDescent_Symmetrization_intertwine_list_prod
-- name    : Formalism.CohomologicalDescent.Symmetrization.intertwine_list_prod
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:37:31.439048+00:00
-- url     : https://prove2.me/theorems/c1daee46-2d9f-56b6-902a-feff646a91c3
-- title:
--   Symmetrization: intertwine list prod
-- statement:
--   The Symmetrization construction uses the intertwine list prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1252-L1261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1252-L1261

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
variable {k R P M : Type*} [CommRing k] [AddCommGroup M] [Module k M] {n : ℕ}
variable [DecidableEq R] [DecidableEq P]
variable [Fintype R]

theorem Formalism.CohomologicalDescent.Symmetrization.intertwine_list_prod {X Y : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    (φ : X →ₗ[k] Y) : ∀ (m : ℕ) (a : Fin m → Module.End k X) (b : Fin m → Module.End k Y),
    (∀ j x, φ (a j x) = b j (φ x)) → ∀ x, φ ((List.ofFn a).prod x) = (List.ofFn b).prod (φ x) := by sorry
