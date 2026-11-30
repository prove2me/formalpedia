-- Prove2me | Theorems.hex_90.hex_b1.Thm_Formalism_CohomologicalDescent_Symmetrization_symMap_swap_contraction_eq
-- name    : Formalism.CohomologicalDescent.Symmetrization.symMap_swap_contraction_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:32:26.766267+00:00
-- url     : https://prove2.me/theorems/90b1a2bd-45fd-415a-a72b-b96180c67921
-- title:
--   Symmetrization: sym Map swap contraction eq
-- statement:
--   The Symmetrization construction uses the sym Map swap contraction eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1032-L1044
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1032-L1044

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
  [Fintype P] [Fintype R] (S : HidaSetting k V P R)

theorem Formalism.CohomologicalDescent.Symmetrization.symMap_swap_contraction_eq (m : ℕ) (v0 : R × P) (z : Tens R P S.W (m + 2)) (t : Fin (m + 1)) :
    S.mu (m + 1) (flippedLetterTerm S (m + 1) v0 z t) =
      S.mu (m + 1) (contr k t.succ v0 (permY k (Equiv.swap 0 t.succ) z)) := by sorry
