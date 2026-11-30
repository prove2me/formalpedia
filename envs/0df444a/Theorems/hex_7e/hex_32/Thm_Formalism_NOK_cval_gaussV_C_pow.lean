-- Prove2me | Theorems.hex_7e.hex_32.Thm_Formalism_NOK_cval_gaussV_C_pow
-- name    : Formalism.NOK.cval_gaussV_C_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T19:03:26.99071+00:00
-- url     : https://prove2.me/theorems/7e32098c-56a3-40fe-aa91-c66606489d97
-- title:
--   NOK: cval gauss V C pow
-- statement:
--   The NOK construction uses the cval gauss V C pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GaussValuationBounds/GaussValueContraction/LemmaCVal.lean#L35-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GaussValuationBounds/GaussValueContraction/LemmaCVal.lean#L35-L38

import Definitions.hex_2e.hex_6e.Def_Formalism_GaussValuationBounds_GaussUnit
import Definitions.hex_08.hex_bb.Def_Formalism_GaussValuationBounds_GaussValueContraction_LemmaCVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.NOK
open scoped ENNReal
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem Formalism.NOK.cval_gaussV_C_pow (hC : GaussC) {ϖ : O} (hϖ : Irreducible ϖ) {x : ℝ} (hx : 0 ≤ x)
    (n : ℕ) : gaussV x (PowerSeries.C (ϖ ^ n)) = (n : ℝ≥0∞) := by sorry
