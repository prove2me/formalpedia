-- Prove2me | Theorems.hex_53.hex_86.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Val_pow_ne_one_of_close
-- name    : Formalism.MainNotions.N.Pv.LocalLengthBound.Val.pow_ne_one_of_close
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:08:57.168817+00:00
-- url     : https://prove2.me/theorems/53861641-bae4-4727-9397-e8d260598cc4
-- title:
--   Val: pow ne one of close
-- statement:
--   The Val construction uses the pow ne one of close property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/ZpowNeOneOfClose.lean#L151-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/ZpowNeOneOfClose.lean#L151-L175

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
variable {p : ℕ} (hp : p.Prime) (hv : v (p : LL) = 1)
include hp hv

theorem Formalism.MainNotions.N.Pv.LocalLengthBound.Val.pow_ne_one_of_close (hp3 : 3 ≤ p) :
    ∀ (m : ℕ) (ξ : LL), 0 < m → (1 : WithTop ℚ) ≤ v (ξ - 1) → ξ ≠ 1 → ξ ^ m ≠ 1 := by sorry
