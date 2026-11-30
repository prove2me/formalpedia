-- Prove2me | Theorems.hex_5c.hex_1a.Thm_Formalism_MainNotions_flipOneThree_Pf_pdZ_eq
-- name    : Formalism.MainNotions.flipOneThree.Pf.pdZ_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:29:02.252898+00:00
-- url     : https://prove2.me/theorems/5c1a2d3f-e139-504f-813b-c62ffc0b21d0
-- title:
--   Pf: pd Z eq
-- statement:
--   The Pf construction uses the pd Z eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/PdAevalScale.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/PdAevalScale.lean#L19-L22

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

theorem Formalism.MainNotions.flipOneThree.Pf.pdZ_eq : pdZ A r = (genY A r).adjugate.transpose * pdW A r := by sorry
