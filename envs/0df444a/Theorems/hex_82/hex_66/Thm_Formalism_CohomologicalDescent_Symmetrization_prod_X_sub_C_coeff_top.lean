-- Prove2me | Theorems.hex_82.hex_66.Thm_Formalism_CohomologicalDescent_Symmetrization_prod_X_sub_C_coeff_top
-- name    : Formalism.CohomologicalDescent.Symmetrization.prod_X_sub_C_coeff_top
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T16:32:16.708898+00:00
-- url     : https://prove2.me/theorems/8266dd0a-303c-470b-a50e-327f87abaa15
-- title:
--   Symmetrization: prod X sub C coeff top
-- statement:
--   The Symmetrization construction uses the prod X sub C coeff top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1601-L1617
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1601-L1617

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

theorem Formalism.CohomologicalDescent.Symmetrization.prod_X_sub_C_coeff_top {A : Type*} [Ring A] : ∀ (n : ℕ) (x : Fin n → A),
    (List.ofFn fun j => (X - C (x j) : A[X])).prod.coeff n = 1 ∧
      ∀ a, n < a → (List.ofFn fun j => (X - C (x j) : A[X])).prod.coeff a = 0 := by sorry
