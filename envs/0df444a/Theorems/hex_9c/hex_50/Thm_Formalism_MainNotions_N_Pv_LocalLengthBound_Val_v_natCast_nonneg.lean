-- Prove2me | Theorems.hex_9c.hex_50.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Val_v_natCast_nonneg
-- name    : Formalism.MainNotions.N.Pv.LocalLengthBound.Val.v_natCast_nonneg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:08:30.505168+00:00
-- url     : https://prove2.me/theorems/9c501f49-f0bc-4ff6-b37a-a021189ce389
-- title:
--   Val: v nat Cast nonneg
-- statement:
--   The Val construction uses the v nat Cast nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/ZpowNeOneOfClose.lean#L9-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/ZpowNeOneOfClose.lean#L9-L14

import Mathlib
import Definitions.hex_85.hex_92.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ZpowNeOneOfClose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound Formalism.MainNotions.N.Pv.LocalLengthBound.Val
variable {LL : Type} [Field LL] (v : AddValuation LL (WithTop ℚ))

theorem Formalism.MainNotions.N.Pv.LocalLengthBound.Val.v_natCast_nonneg (m : ℕ) : 0 ≤ v (m : LL) := by sorry
