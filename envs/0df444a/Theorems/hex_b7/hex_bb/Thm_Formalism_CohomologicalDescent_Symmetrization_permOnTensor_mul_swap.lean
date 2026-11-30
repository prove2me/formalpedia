-- Prove2me | Theorems.hex_b7.hex_bb.Thm_Formalism_CohomologicalDescent_Symmetrization_permOnTensor_mul_swap
-- name    : Formalism.CohomologicalDescent.Symmetrization.permOnTensor_mul_swap
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:34:07.658047+00:00
-- url     : https://prove2.me/theorems/b7bb5e25-334e-580c-81dd-a06be3f0f07c
-- title:
--   Symmetrization: perm On Tensor mul swap
-- statement:
--   The Symmetrization construction uses the perm On Tensor mul swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L488-L491
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L488-L491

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
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
variable (k : Type*) {R P M : Type*} [CommRing k] [AddCommGroup M] [Module k M] {n : ℕ}
variable [DecidableEq R] [DecidableEq P]
variable [Fintype R]

theorem Formalism.CohomologicalDescent.Symmetrization.permOnTensor_mul_swap (σ : Equiv.Perm (Fin n)) (a b : Fin n) :
    (permY k σ * permY k (Equiv.swap a b) : Module.End k (Tens R P M n)) =
      permY k (Equiv.swap (σ a) (σ b)) * permY k σ := by sorry
