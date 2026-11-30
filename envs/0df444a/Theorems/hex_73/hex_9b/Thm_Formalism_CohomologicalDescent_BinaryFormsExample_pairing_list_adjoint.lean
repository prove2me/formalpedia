-- Prove2me | Theorems.hex_73.hex_9b.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_pairing_list_adjoint
-- name    : Formalism.CohomologicalDescent.BinaryFormsExample.pairing_list_adjoint
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:31:18.336078+00:00
-- url     : https://prove2.me/theorems/739bf33e-a386-585b-86a0-a1ea1e635909
-- title:
--   Binary Forms Example: pairing list adjoint
-- statement:
--   The Binary Forms Example construction uses the pairing list adjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/BinaryFormsExample.lean#L91-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/BinaryFormsExample.lean#L91-L93

import Definitions.hex_23.hex_34.Def_Formalism_PieriBlockIdeals_LemmaDSkeletonUnit
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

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

theorem Formalism.CohomologicalDescent.BinaryFormsExample.pairing_list_adjoint (S : HidaSetting k V P R) (B : LinearMap.BilinForm k V) (h : Contra S B) (L : List (R × P)) (x y : V) :
    B ((L.map S.f).prod x) y = B x ((L.map S.e).prod y) := by sorry
