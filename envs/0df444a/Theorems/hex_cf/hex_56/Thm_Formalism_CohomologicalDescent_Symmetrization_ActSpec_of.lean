-- Prove2me | Theorems.hex_cf.hex_56.Thm_Formalism_CohomologicalDescent_Symmetrization_ActSpec_of
-- name    : Formalism.CohomologicalDescent.Symmetrization.ActSpec_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:31:18.98936+00:00
-- url     : https://prove2.me/theorems/cf56d23d-4225-5d16-94ac-fecf293b43ea
-- title:
--   Symmetrization: Act Spec of
-- statement:
--   The Symmetrization construction uses the Act Spec of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1549-L1553
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1549-L1553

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
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
variable {k V P R : Type} [Field k] [CharZero k] [AddCommGroup V] [Module k V] [DecidableEq P] [DecidableEq R]
  [Fintype P] [Fintype R]

theorem Formalism.CohomologicalDescent.Symmetrization.ActSpec_of (h3 : MuEquivariant) (h4 : WordSpec) : ActSpec := by sorry
