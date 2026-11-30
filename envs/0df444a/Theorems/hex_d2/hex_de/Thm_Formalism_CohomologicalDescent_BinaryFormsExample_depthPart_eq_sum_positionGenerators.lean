-- Prove2me | Theorems.hex_d2.hex_de.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_depthPart_eq_sum_positionGenerators
-- name    : Formalism.CohomologicalDescent.BinaryFormsExample.depthPart_eq_sum_positionGenerators
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:31:50.682901+00:00
-- url     : https://prove2.me/theorems/d2dee337-0039-458f-bd6b-558b88ea09c0
-- title:
--   Binary Forms Example: depth Part eq sum position Generators
-- statement:
--   The Binary Forms Example construction uses the depth Part eq sum position Generators property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/BinaryFormsExample.lean#L467-L478
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/BinaryFormsExample.lean#L467-L478

import Definitions.hex_23.hex_34.Def_Formalism_PieriBlockIdeals_LemmaDSkeletonUnit
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.BinaryFormsExample
open Formalism.CohomologicalDescent.Symmetrization

theorem Formalism.CohomologicalDescent.BinaryFormsExample.depthPart_eq_sum_positionGenerators {k R P M : Type*} [CommRing k] [AddCommGroup M] [Module k M] [DecidableEq R] [DecidableEq P]
    (EM : R → R → Module.End k M) (n j : ℕ) (hj : j ≤ n) (b b' : R) :
    (Dpart k EM j b b' : Module.End k (Tens R P M n)) = ∑ i ∈ Finset.range (j + 1), factorGenerator k EM n i b b' := by sorry
