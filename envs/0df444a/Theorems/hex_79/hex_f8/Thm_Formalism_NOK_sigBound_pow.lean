-- Prove2me | Theorems.hex_79.hex_f8.Thm_Formalism_NOK_sigBound_pow
-- name    : Formalism.NOK.sigBound_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T19:14:47.235424+00:00
-- url     : https://prove2.me/theorems/79f8b213-ce05-4227-85ff-7d055c9c3fb7
-- title:
--   NOK: sig Bound pow
-- statement:
--   The NOK construction uses the sig Bound pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GaussValuationBounds/GaussValueContraction/SigBound.lean#L5-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GaussValuationBounds/GaussValueContraction/SigBound.lean#L5-L22

import Definitions.hex_15.hex_08.Def_Formalism_GaussValuationBounds_Statement
import Definitions.hex_39.hex_ff.Def_Formalism_GaussValuationBounds_GaussValueContraction_SigBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.NOK

theorem Formalism.NOK.sigBound_pow (L a : ℝ) (k : ℕ) (hL : 3 ≤ L) (ha : a = L - 1) :
    L * a ^ (k + 2) ≤ 3 / 2 * L ^ k * a ^ 3 := by sorry
