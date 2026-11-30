-- Prove2me | Theorems.hex_4f.hex_7b.Thm_GlobalTheory_SignedHC_nMinus_liftMinus
-- name    : GlobalTheory.SignedHC.nMinus_liftMinus
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:58:16.061948+00:00
-- url     : https://prove2.me/theorems/4f7baa04-a253-5801-9e01-af8970814b31
-- title:
--   Signed HC: n Minus lift Minus
-- statement:
--   The Signed HC construction uses the n Minus lift Minus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L426-L429
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L426-L429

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

theorem GlobalTheory.SignedHC.nMinus_liftMinus (c : ℚ) (t : ℕ) (S : SPar) : nMinus (liftMinus c t S) =
    (S.filter fun x => x.1 ≤ c ∧ x.2 = false).card + (S.filter fun x => c < x.1 ∧ x.2 = true).card := by sorry
