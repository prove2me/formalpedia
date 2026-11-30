-- Prove2me | Theorems.hex_5f.hex_ea.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_eval_map_intCast
-- name    : Formalism.CohomologicalDescent.BinaryFormsExample.eval_map_intCast
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:28:40.753162+00:00
-- url     : https://prove2.me/theorems/5fea3342-655c-5d6e-adf5-fffbd1b8ef70
-- title:
--   Binary Forms Example: eval map int Cast
-- statement:
--   The Binary Forms Example construction uses the eval map int Cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/BinaryFormsExample.lean#L337-L340
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/BinaryFormsExample.lean#L337-L340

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

theorem Formalism.CohomologicalDescent.BinaryFormsExample.eval_map_intCast {A : Type} [CommRing A] (f : ℤ[X]) (c : ℤ) :
    (f.map (Int.castRingHom A)).eval (c : A) = ((f.eval c : ℤ) : A) := by sorry
