-- Prove2me | Theorems.hex_aa.hex_f9.Thm_Formalism_CohomologicalDescent_Symmetrization_symMap_single_eq_wordProduct
-- name    : Formalism.CohomologicalDescent.Symmetrization.symMap_single_eq_wordProduct
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:31:56.640906+00:00
-- url     : https://prove2.me/theorems/aaf947a4-65a6-51ca-955a-228ebbb4568d
-- title:
--   Symmetrization: sym Map single eq word Product
-- statement:
--   The Symmetrization construction uses the sym Map single eq word Product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1540-L1547
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1540-L1547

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

theorem Formalism.CohomologicalDescent.Symmetrization.symMap_single_eq_wordProduct (S : HidaSetting k V P R) (n : ℕ) (g : Fin n → R × P) (u : S.W) :
    S.mu n (Pi.single g u) = S.Fw g (u : V) := by sorry
