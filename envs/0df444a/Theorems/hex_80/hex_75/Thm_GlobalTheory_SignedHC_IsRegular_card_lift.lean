-- Prove2me | Theorems.hex_80.hex_75.Thm_GlobalTheory_SignedHC_IsRegular_card_lift
-- name    : GlobalTheory.SignedHC.IsRegular.card_lift
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:58:17.92086+00:00
-- url     : https://prove2.me/theorems/8075c473-a6df-574b-8077-287be7321a34
-- title:
--   Is Regular: card lift
-- statement:
--   The Is Regular construction uses the card lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L387-L389
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L387-L389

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

theorem GlobalTheory.SignedHC.IsRegular.card_lift {S : SPar} (hS : IsRegular S) (o : Orientation) {c : ℚ} {t : ℕ}
    (h : Disjoint (entries S) (TPar.block c t)) : (SignedHC.lift o c t S).card = S.card + t := by sorry
