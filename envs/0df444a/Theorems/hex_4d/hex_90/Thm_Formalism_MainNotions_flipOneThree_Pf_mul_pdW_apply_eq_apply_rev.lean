-- Prove2me | Theorems.hex_4d.hex_90.Thm_Formalism_MainNotions_flipOneThree_Pf_mul_pdW_apply_eq_apply_rev
-- name    : Formalism.MainNotions.flipOneThree.Pf.mul_pdW_apply_eq_apply_rev
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:29:01.786627+00:00
-- url     : https://prove2.me/theorems/4d906784-07ce-59d3-8cc5-85dbcb5d2b8d
-- title:
--   Pf: mul pd W apply eq apply rev
-- statement:
--   The Pf construction uses the mul pd W apply eq apply rev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/PdAevalScale.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/PdAevalScale.lean#L15-L17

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

theorem Formalism.MainNotions.flipOneThree.Pf.mul_pdW_apply_eq_apply_rev (M : Matrix (Fin r) (Fin r) (MvPolynomial (Fin r × Fin r) A)) (i j : Fin r) :
    (M * pdW A r) i j = M i j.rev := by sorry
