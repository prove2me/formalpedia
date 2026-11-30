-- Prove2me | Theorems.hex_72.hex_ab.Thm_GlobalTheory_SignedHC_entries_lift
-- name    : GlobalTheory.SignedHC.entries_lift
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:19:00.352234+00:00
-- url     : https://prove2.me/theorems/72abd81e-4cfc-5310-bf1f-b1292e69c7de
-- title:
--   Signed HC: entries lift
-- statement:
--   The Signed HC construction uses the entries lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L348-L351
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L348-L351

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

theorem GlobalTheory.SignedHC.entries_lift (o : Orientation) (c : ℚ) (t : ℕ) (S : SPar) :
    entries (lift o c t S) = entries S ∪ TPar.block c t := by sorry
