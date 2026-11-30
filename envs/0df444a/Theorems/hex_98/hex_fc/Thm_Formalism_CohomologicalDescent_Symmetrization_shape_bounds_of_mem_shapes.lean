-- Prove2me | Theorems.hex_98.hex_fc.Thm_Formalism_CohomologicalDescent_Symmetrization_shape_bounds_of_mem_shapes
-- name    : Formalism.CohomologicalDescent.Symmetrization.shape_bounds_of_mem_shapes
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:32:03.82457+00:00
-- url     : https://prove2.me/theorems/98fcf02b-ae14-5241-8de9-740d3fc2a95c
-- title:
--   Symmetrization: shape bounds of mem shapes
-- statement:
--   The Symmetrization construction uses the shape bounds of mem shapes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L2074-L2078
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L2074-L2078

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
open Polynomial
open Polynomial
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization

theorem Formalism.CohomologicalDescent.Symmetrization.shape_bounds_of_mem_shapes {p w i q : ℕ} {lam2 tau : Fin q → ℕ} (h : tau ∈ LD.shapes p w i lam2) :
    (∀ a, lam2 a ≤ tau a ∧ tau a ≤ lam2 a + i) ∧ ∑ a, tau a = ∑ a, lam2 a + i := by sorry
