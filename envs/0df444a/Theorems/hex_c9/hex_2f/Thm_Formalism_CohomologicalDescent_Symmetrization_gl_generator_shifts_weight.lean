-- Prove2me | Theorems.hex_c9.hex_2f.Thm_Formalism_CohomologicalDescent_Symmetrization_gl_generator_shifts_weight
-- name    : Formalism.CohomologicalDescent.Symmetrization.gl_generator_shifts_weight
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:32:27.26563+00:00
-- url     : https://prove2.me/theorems/c92f0365-6192-5657-9f93-5bdab129f4a7
-- title:
--   Symmetrization: gl generator shifts weight
-- statement:
--   The Symmetrization construction uses the gl generator shifts weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1834-L1853
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/Symmetrization.lean#L1834-L1853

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

theorem Formalism.CohomologicalDescent.Symmetrization.gl_generator_shifts_weight (S : HidaSetting k V P R) (κ : P ⊕ R → ℤ) (a' b' : P ⊕ R) (u : V) (hu : u ∈ S.wt κ) :
    S.E a' b' u ∈ S.wt (κ + Pi.single a' 1 - Pi.single b' 1) := by sorry
