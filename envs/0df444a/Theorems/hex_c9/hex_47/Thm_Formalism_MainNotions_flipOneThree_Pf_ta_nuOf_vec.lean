-- Prove2me | Theorems.hex_c9.hex_47.Thm_Formalism_MainNotions_flipOneThree_Pf_ta_nuOf_vec
-- name    : Formalism.MainNotions.flipOneThree.Pf.ta_nuOf_vec
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:08:20.632262+00:00
-- url     : https://prove2.me/theorems/c94767ee-0142-5acd-abed-24f1dd0c9429
-- title:
--   Pf: ta nu Of vec
-- statement:
--   The Pf construction uses the ta nu Of vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/ExplicitMapOntoTwoLetterSpace.lean#L126-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/ExplicitMapOntoTwoLetterSpace.lean#L126-L136

import Definitions.hex_bc.hex_a8.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_TieDefs
import Definitions.hex_47.hex_b6.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_ExplicitMapOntoTwoLetterSpace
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
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.CountingSumsFrames.Har4 Formalism.GradedWeylDivisibility MvPolynomial

theorem Formalism.MainNotions.flipOneThree.Pf.ta_nuOf_vec (m P : ℕ) (hm : 1 ≤ m) : nuOf (letterWt m P true) = fun t => if t = 0 then P else 0 := by sorry
