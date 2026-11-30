-- Prove2me | Theorems.hex_ac.hex_d9.Thm_Formalism_CohomologicalDescent_Symmetrization_diagFirst_lowering_commutator
-- name    : Formalism.CohomologicalDescent.Symmetrization.diagFirst_lowering_commutator
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:31:59.652229+00:00
-- url     : https://prove2.me/theorems/acd9587d-5601-44b8-b51e-79cc3f1f9a9b
-- title:
--   Symmetrization: diag First lowering commutator
-- statement:
--   The Symmetrization construction uses the diag First lowering commutator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L785-L798
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L785-L798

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

theorem Formalism.CohomologicalDescent.Symmetrization.diagFirst_lowering_commutator (α β : P) (v : R × P) (x : V) : S.E (Sum.inl α) (Sum.inl β) (S.f v x) =
    S.f v (S.E (Sum.inl α) (Sum.inl β) x) - (if v.2 = α then S.f (v.1, β) x else 0) := by sorry
