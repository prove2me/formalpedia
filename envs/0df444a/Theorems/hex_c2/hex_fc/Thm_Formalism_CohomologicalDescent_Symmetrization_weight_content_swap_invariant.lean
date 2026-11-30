-- Prove2me | Theorems.hex_c2.hex_fc.Thm_Formalism_CohomologicalDescent_Symmetrization_weight_content_swap_invariant
-- name    : Formalism.CohomologicalDescent.Symmetrization.weight_content_swap_invariant
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:32:04.063499+00:00
-- url     : https://prove2.me/theorems/c2fc02d1-8c0b-5008-a536-93eb1cdb23a3
-- title:
--   Symmetrization: weight content swap invariant
-- statement:
--   The Symmetrization construction uses the weight content swap invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1809-L1815
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1809-L1815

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
variable {R P : Type*} [DecidableEq R] [DecidableEq P]

theorem Formalism.CohomologicalDescent.Symmetrization.weight_content_swap_invariant {n : ℕ} (g : Fin n → R × P) (σ : Equiv.Perm (Fin n)) :
    beta (cont (fun s => ((g (σ s)).1, (g s).2))) = beta (cont g) := by sorry
