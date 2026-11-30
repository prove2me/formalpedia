-- Prove2me | Theorems.hex_5a.hex_8d.Thm_Formalism_NOK_cval_gaussV_prod
-- name    : Formalism.NOK.cval_gaussV_prod
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T19:03:42.540122+00:00
-- url     : https://prove2.me/theorems/5a8d5871-1f31-483a-a8b7-4ba6e201f236
-- title:
--   NOK: cval gauss V prod
-- statement:
--   The NOK construction uses the cval gauss V prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GaussValuationBounds/GaussValueContraction/LemmaCVal.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GaussValuationBounds/GaussValueContraction/LemmaCVal.lean#L19-L24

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

theorem Formalism.NOK.cval_gaussV_prod (hM : GaussMul) (hU : GaussUnit) {x : ℝ} (hx : 0 < x)
    (f : ℕ → PowerSeries O) (n : ℕ) :
    gaussV x (∏ s ∈ Finset.range n, f s) = ∑ s ∈ Finset.range n, gaussV x (f s) := by sorry
