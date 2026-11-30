-- Prove2me | Theorems.hex_d5.hex_80.Thm_Formalism_MainNotions_flipOneThree_Pf_detY_eq
-- name    : Formalism.MainNotions.flipOneThree.Pf.detY_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:31:30.439567+00:00
-- url     : https://prove2.me/theorems/d5805b0c-8f11-5ab5-9f06-11adfe94d9cb
-- title:
--   Pf: det Y eq
-- statement:
--   The Pf construction uses the det Y eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/PdAevalScale.lean#L47-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/PdAevalScale.lean#L47-L47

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

theorem Formalism.MainNotions.flipOneThree.Pf.detY_eq : detY A r = (genY A r).det := by sorry
