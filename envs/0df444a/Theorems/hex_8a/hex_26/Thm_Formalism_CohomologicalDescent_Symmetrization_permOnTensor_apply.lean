-- Prove2me | Theorems.hex_8a.hex_26.Thm_Formalism_CohomologicalDescent_Symmetrization_permOnTensor_apply
-- name    : Formalism.CohomologicalDescent.Symmetrization.permOnTensor_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T05:59:08.918116+00:00
-- url     : https://prove2.me/theorems/8a26e697-84be-432d-95f5-2feaec0b3a3a
-- title:
--   Symmetrization: perm On Tensor apply
-- statement:
--   The Symmetrization construction uses the perm On Tensor apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1187-L1187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1187-L1187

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

theorem Formalism.CohomologicalDescent.Symmetrization.permOnTensor_apply (σ : Equiv.Perm (Fin n)) (z : Tens R P M n) (g) : perm k σ z g = z (g ∘ σ) := by sorry
