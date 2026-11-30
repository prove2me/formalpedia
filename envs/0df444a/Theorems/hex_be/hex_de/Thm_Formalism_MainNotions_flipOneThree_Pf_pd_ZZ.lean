-- Prove2me | Theorems.hex_be.hex_de.Thm_Formalism_MainNotions_flipOneThree_Pf_pd_ZZ
-- name    : Formalism.MainNotions.flipOneThree.Pf.pd_ZZ
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:01:59.340185+00:00
-- url     : https://prove2.me/theorems/bedecdde-2495-5f3f-a170-ed441e167662
-- title:
--   Pf: pd ZZ
-- statement:
--   The Pf construction uses the pd ZZ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/PdAevalScale.lean#L57-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/PdAevalScale.lean#L57-L95

import Definitions.hex_c4.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_DetFactsPAlt
import Definitions.hex_4f.hex_8f.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_PdAevalScale
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.GradedWeylDivisibility MvPolynomial
variable (A : Type) [CommRing A] (r : ℕ)

theorem Formalism.MainNotions.flipOneThree.Pf.pd_ZZ : (genY A r).det • (cofY A r).mapMatrix (pdZ A r) =
    ((pdW A r).det * (genY A r).det ^ (r - 1)) • genY A r := by sorry
