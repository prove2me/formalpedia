-- Prove2me | Theorems.hex_c7.hex_d0.Thm_Formalism_NOK_wStep_contract
-- name    : Formalism.NOK.wStep_contract
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T19:14:58.347273+00:00
-- url     : https://prove2.me/theorems/c7d0eb1f-a78d-4333-a274-eccb0d1836d0
-- title:
--   NOK: w Step contract
-- statement:
--   The NOK construction uses the w Step contract property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GaussValuationBounds/GaussValueContraction/WStepContract.lean#L21-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GaussValuationBounds/GaussValueContraction/WStepContract.lean#L21-L32

import Definitions.hex_15.hex_08.Def_Formalism_GaussValuationBounds_Statement
import Definitions.hex_14.hex_78.Def_Formalism_GaussValuationBounds_GaussValueContraction_WStepContract
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.NOK

theorem Formalism.NOK.wStep_contract {ℓ H lam z t : ℝ} (hℓ : 3 ≤ ℓ) (hlam : 0 ≤ lam) (hz : 0 ≤ z)
    (hH : H + lam = (ℓ - 1) * t) :
    WStep ℓ H lam ((ℓ - 1) * z + t + 2) ≤ z + t + 2 := by sorry
