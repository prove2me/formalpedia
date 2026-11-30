-- Prove2me | Theorems.hex_da.hex_1b.Thm_GlobalTheory_SignedHC_plus_union
-- name    : GlobalTheory.SignedHC.plus_union
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:11:27.407551+00:00
-- url     : https://prove2.me/theorems/da1bf42d-67c9-57fb-8e99-bc09c5e6dceb
-- title:
--   Signed HC: plus union
-- statement:
--   The Signed HC construction uses the plus union property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L79-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L79-L79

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

theorem GlobalTheory.SignedHC.plus_union (E E' : Finset ℚ) : plus (E ∪ E') = plus E ∪ plus E' := by sorry
