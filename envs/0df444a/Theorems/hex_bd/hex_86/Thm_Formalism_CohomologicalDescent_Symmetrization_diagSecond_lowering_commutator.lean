-- Prove2me | Theorems.hex_bd.hex_86.Thm_Formalism_CohomologicalDescent_Symmetrization_diagSecond_lowering_commutator
-- name    : Formalism.CohomologicalDescent.Symmetrization.diagSecond_lowering_commutator
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:31:27.036211+00:00
-- url     : https://prove2.me/theorems/bd866b04-f6bc-5152-b862-9ecafbaae3c1
-- title:
--   Symmetrization: diag Second lowering commutator
-- statement:
--   The Symmetrization construction uses the diag Second lowering commutator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L771-L783
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L771-L783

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

theorem Formalism.CohomologicalDescent.Symmetrization.diagSecond_lowering_commutator (c d : R) (v : R × P) (x : V) : S.E (Sum.inr c) (Sum.inr d) (S.f v x) =
    S.f v (S.E (Sum.inr c) (Sum.inr d) x) + (if d = v.1 then S.f (c, v.2) x else 0) := by sorry
