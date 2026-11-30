-- Prove2me | Theorems.hex_91.hex_19.Thm_Formalism_ExponentWindows_E_CL_lifts_mod_const_of_one_down
-- name    : Formalism.ExponentWindows.E.CL.lifts_mod_const_of_one_down
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T21:30:41.017823+00:00
-- url     : https://prove2.me/theorems/9119f37d-1d97-4e69-83f0-6224a9116b27
-- title:
--   CL: lifts mod const of one down
-- statement:
--   The CL construction uses the lifts mod const of one down property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/ArcLiftOfLocalizationData.lean#L372-L381
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/ArcLiftOfLocalizationData.lean#L372-L381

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

theorem Formalism.ExponentWindows.E.CL.lifts_mod_const_of_one_down : ConstLiftD := by sorry
