-- Prove2me | Theorems.hex_c3.hex_a0.Thm_Formalism_CohomologicalDescent_Symmetrization_list_raising_mem_weightSpace
-- name    : Formalism.CohomologicalDescent.Symmetrization.list_raising_mem_weightSpace
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:34:05.248695+00:00
-- url     : https://prove2.me/theorems/c3a04e6c-644a-58e9-ab0e-11c4c49aa5ad
-- title:
--   Symmetrization: list raising mem weight Space
-- statement:
--   The Symmetrization construction uses the list raising mem weight Space property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1855-L1866
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1855-L1866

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
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
variable {k V P R : Type*} [CommRing k] [AddCommGroup V] [Module k V] [DecidableEq P] [DecidableEq R]

theorem Formalism.CohomologicalDescent.Symmetrization.list_raising_mem_weightSpace (S : HidaSetting k V P R) (l : List (R × P)) (ν : P ⊕ R → ℤ) (v : V) (hv : v ∈ S.wt ν) :
    (l.map S.e).prod v ∈ S.wt (ν + weightOfMultiset (l : Multiset (R × P))) := by sorry
