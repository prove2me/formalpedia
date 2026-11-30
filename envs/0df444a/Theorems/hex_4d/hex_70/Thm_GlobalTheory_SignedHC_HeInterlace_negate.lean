-- Prove2me | Theorems.hex_4d.hex_70.Thm_GlobalTheory_SignedHC_HeInterlace_negate
-- name    : GlobalTheory.SignedHC.HeInterlace.negate
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:58:13.024135+00:00
-- url     : https://prove2.me/theorems/4d70ea87-427b-55ab-b62b-96efad15e78a
-- title:
--   He Interlace: negate
-- statement:
--   The He Interlace construction uses the negate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L576-L591
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L576-L591

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Finset
open GlobalTheory GlobalTheory.SignedHC

theorem GlobalTheory.SignedHC.HeInterlace.negate {S T : SPar} (h : HeInterlace S T) : HeInterlace (negate S) (negate T) := by sorry
