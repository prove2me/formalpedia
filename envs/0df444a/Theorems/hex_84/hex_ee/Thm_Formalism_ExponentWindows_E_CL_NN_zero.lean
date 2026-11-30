-- Prove2me | Theorems.hex_84.hex_ee.Thm_Formalism_ExponentWindows_E_CL_NN_zero
-- name    : Formalism.ExponentWindows.E.CL.NN_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T21:34:56.288078+00:00
-- url     : https://prove2.me/theorems/84ee1b60-ae6b-4265-97e2-dbb938e68d34
-- title:
--   CL: NN zero
-- statement:
--   The CL construction uses the NN zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/ArcLiftOfLocalizationData.lean#L341-L343
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/ArcLiftOfLocalizationData.lean#L341-L343

import Mathlib
import Definitions.hex_61.hex_ac.Def_Formalism_DistinguishedUnitIdeals_ArcLiftOfLocalizationData
import Definitions.hex_9d.hex_f8.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ArcLiftOfLocalizationData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E Formalism.ExponentWindows.E.CL
open PowerSeries
variable {O : Type} [CommRing O]

theorem Formalism.ExponentWindows.E.CL.NN_zero {r : ℕ} (ϖ : O) (p : ℕ → PowerSeries O) (H b : ℕ → ℕ) (kind : ℕ → Kind)
    (V : ℕ → Submodule O (Fin r → O)) (ell : ℕ) : NN ϖ p H b kind V ell 0 := by sorry
