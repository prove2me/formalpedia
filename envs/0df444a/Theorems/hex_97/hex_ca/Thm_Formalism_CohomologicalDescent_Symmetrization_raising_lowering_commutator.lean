-- Prove2me | Theorems.hex_97.hex_ca.Thm_Formalism_CohomologicalDescent_Symmetrization_raising_lowering_commutator
-- name    : Formalism.CohomologicalDescent.Symmetrization.raising_lowering_commutator
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:31:58.080805+00:00
-- url     : https://prove2.me/theorems/97ca6af3-3e6b-58e6-9904-a50005368281
-- title:
--   Symmetrization: raising lowering commutator
-- statement:
--   The Symmetrization construction uses the raising lowering commutator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L757-L769
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L757-L769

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
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
variable {k V P R : Type*} [CommRing k] [AddCommGroup V] [Module k V] [DecidableEq P] [DecidableEq R]
  (S : HidaSetting k V P R)

theorem Formalism.CohomologicalDescent.Symmetrization.raising_lowering_commutator (v0 v : R × P) (x : V) : S.e v0 (S.f v x) = S.f v (S.e v0 x) +
    ((if v0.1 = v.1 then S.E (Sum.inl v0.2) (Sum.inl v.2) x else 0) -
      (if v.2 = v0.2 then S.E (Sum.inr v.1) (Sum.inr v0.1) x else 0)) := by sorry
