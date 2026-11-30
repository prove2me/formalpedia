-- Prove2me | Theorems.hex_cd.hex_07.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_pairing_word_adjoint
-- name    : Formalism.CohomologicalDescent.BinaryFormsExample.pairing_word_adjoint
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:32:30.66886+00:00
-- url     : https://prove2.me/theorems/cd077b17-72d8-5bd8-87c6-d8b8d323fc73
-- title:
--   Binary Forms Example: pairing word adjoint
-- statement:
--   The Binary Forms Example construction uses the pairing word adjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/BinaryFormsExample.lean#L99-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/BinaryFormsExample.lean#L99-L101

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
variable {k V P R : Type*} [CommRing k] [AddCommGroup V] [Module k V] [DecidableEq P] [DecidableEq R]

theorem Formalism.CohomologicalDescent.BinaryFormsExample.pairing_word_adjoint (S : HidaSetting k V P R) (B : LinearMap.BilinForm k V) (h : Contra S B) {n : ℕ} (g : Fin n → R × P)
    (x y : V) : B (S.Fw g x) y = B x (S.Ew g y) := by sorry
