-- Prove2me | Theorems.hex_c2.hex_6f.Thm_Formalism_CohomologicalDescent_Symmetrization_symMap_succ_eq_sum_contract
-- name    : Formalism.CohomologicalDescent.Symmetrization.symMap_succ_eq_sum_contract
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T05:54:39.177568+00:00
-- url     : https://prove2.me/theorems/c26fa927-72e0-4c88-b776-fa7442d646f1
-- title:
--   Symmetrization: sym Map succ eq sum contract
-- statement:
--   The Symmetrization construction uses the sym Map succ eq sum contract property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L841-L848
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L841-L848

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
variable [Fintype P] [Fintype R]

theorem Formalism.CohomologicalDescent.Symmetrization.symMap_succ_eq_sum_contract (n : ℕ) (j : Fin (n + 1)) (z : Tens R P S.W (n + 1)) :
    S.mu (n + 1) z = ∑ v, S.f v (S.mu n (contr k j v z)) := by sorry
