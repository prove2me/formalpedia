-- Prove2me | Theorems.hex_a0.hex_89.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_natCast_sub_injective
-- name    : Formalism.CohomologicalDescent.BinaryFormsExample.natCast_sub_injective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T16:32:12.865059+00:00
-- url     : https://prove2.me/theorems/a089712a-e4d8-5853-8487-8d2b0a9c6c3d
-- title:
--   Binary Forms Example: nat Cast sub injective
-- statement:
--   The Binary Forms Example construction uses the nat Cast sub injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/BinaryFormsExample.lean#L435-L438
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/BinaryFormsExample.lean#L435-L438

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

theorem Formalism.CohomologicalDescent.BinaryFormsExample.natCast_sub_injective {k : Type*} [Field k] [CharZero k] (c : k) : Function.Injective (fun n : ℕ => c - (n : k)) := by sorry
