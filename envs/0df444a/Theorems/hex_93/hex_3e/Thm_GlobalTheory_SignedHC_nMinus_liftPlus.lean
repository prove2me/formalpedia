-- Prove2me | Theorems.hex_93.hex_3e.Thm_GlobalTheory_SignedHC_nMinus_liftPlus
-- name    : GlobalTheory.SignedHC.nMinus_liftPlus
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:58:18.485859+00:00
-- url     : https://prove2.me/theorems/933ee23e-9e97-5ce4-9429-f6cda0a3bfbb
-- title:
--   Signed HC: n Minus lift Plus
-- statement:
--   The Signed HC construction uses the n Minus lift Plus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L421-L424
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L421-L424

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

theorem GlobalTheory.SignedHC.nMinus_liftPlus (c : ℚ) (t : ℕ) (S : SPar) : nMinus (liftPlus c t S) =
    (S.filter fun x => c ≤ x.1 ∧ x.2 = false).card + (S.filter fun x => x.1 < c ∧ x.2 = true).card := by sorry
