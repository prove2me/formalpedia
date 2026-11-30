-- Prove2me | Theorems.hex_88.hex_da.Thm_Formalism_CohomologicalDescent_Symmetrization_descendToCoinvariants_toSym
-- name    : Formalism.CohomologicalDescent.Symmetrization.descendToCoinvariants_toSym
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:31:28.996344+00:00
-- url     : https://prove2.me/theorems/88da13dd-4d3d-5b9e-af95-76859cf70d42
-- title:
--   Symmetrization: descend To Coinvariants to Sym
-- statement:
--   The Symmetrization construction uses the descend To Coinvariants to Sym property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1674-L1686
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1674-L1686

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
open Polynomial
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
variable {K R P M : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M] [DecidableEq R] [DecidableEq P]
  [Fintype R] [Fintype P] {n : ℕ}

theorem Formalism.CohomologicalDescent.Symmetrization.descendToCoinvariants_toSym (T : Module.End K (Tens R P M n)) (hT : ∀ σ, Commute (perm K σ) T) (z : Tens R P M n) :
    descendToCoinvariants T (toSym K z) = toSym K (T z) := by sorry
