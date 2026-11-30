-- Prove2me | Theorems.hex_66.hex_3a.Thm_Formalism_ExponentWindows_coprimeProd_statement
-- name    : Formalism.ExponentWindows.coprimeProd_statement
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:27:29.06166+00:00
-- url     : https://prove2.me/theorems/663ad443-874b-4215-a492-8429db8e52d3
-- title:
--   Exponent Windows: coprime Prod statement
-- statement:
--   The Exponent Windows construction uses the coprime Prod statement property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/GroundTheory.lean#L152-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/GroundTheory.lean#L152-L168

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
open PowerSeries

theorem Formalism.ExponentWindows.coprimeProd_statement : CoprimeProd := by sorry
