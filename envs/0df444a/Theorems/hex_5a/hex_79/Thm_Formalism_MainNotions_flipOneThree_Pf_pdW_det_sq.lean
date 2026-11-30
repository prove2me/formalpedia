-- Prove2me | Theorems.hex_5a.hex_79.Thm_Formalism_MainNotions_flipOneThree_Pf_pdW_det_sq
-- name    : Formalism.MainNotions.flipOneThree.Pf.pdW_det_sq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:11:46.506021+00:00
-- url     : https://prove2.me/theorems/5a795867-6082-579a-b894-9ef7790d80dd
-- title:
--   Pf: pd W det sq
-- statement:
--   The Pf construction uses the pd W det sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/PdAevalScale.lean#L40-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/PdAevalScale.lean#L40-L41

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

theorem Formalism.MainNotions.flipOneThree.Pf.pdW_det_sq : (pdW A r).det * (pdW A r).det = 1 := by sorry
