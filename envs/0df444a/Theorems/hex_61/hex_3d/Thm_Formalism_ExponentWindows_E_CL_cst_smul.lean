-- Prove2me | Theorems.hex_61.hex_3d.Thm_Formalism_ExponentWindows_E_CL_cst_smul
-- name    : Formalism.ExponentWindows.E.CL.cst_smul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T21:40:24.356496+00:00
-- url     : https://prove2.me/theorems/613df41d-1096-49d8-82e9-3f698f5b6725
-- title:
--   CL: cst smul
-- statement:
--   The CL construction uses the cst smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/ArcLiftOfLocalizationData.lean#L330-L332
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/ArcLiftOfLocalizationData.lean#L330-L332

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

theorem Formalism.ExponentWindows.E.CL.cst_smul {r : ℕ} (a : O) (v : Fin r → O) : cst (a • v) = C a • cst v := by sorry
