-- Prove2me | Theorems.hex_c5.hex_9f.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_range_symMap_le_eigenspace
-- name    : Formalism.CohomologicalDescent.BinaryFormsExample.range_symMap_le_eigenspace
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T16:32:20.661355+00:00
-- url     : https://prove2.me/theorems/c59f0d25-722c-537e-bb3d-7401b400e255
-- title:
--   Binary Forms Example: range sym Map le eigenspace
-- statement:
--   The Binary Forms Example construction uses the range sym Map le eigenspace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/BinaryFormsExample.lean#L440-L445
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/BinaryFormsExample.lean#L440-L445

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

theorem Formalism.CohomologicalDescent.BinaryFormsExample.range_symMap_le_eigenspace {k V P R : Type} [CommRing k] [AddCommGroup V] [Module k V] [DecidableEq P] [DecidableEq R]
    [Fintype P] [Fintype R] (S : HidaSetting k V P R) (n : ℕ) (x : V) (hx : x ∈ LinearMap.range (S.mu n)) :
    x ∈ (∑ α : P, S.E (Sum.inl α) (Sum.inl α)).eigenspace ((Fintype.card P : k) * S.w - (n : k)) := by sorry
