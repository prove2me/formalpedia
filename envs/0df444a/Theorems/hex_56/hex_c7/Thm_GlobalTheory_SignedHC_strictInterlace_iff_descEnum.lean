-- Prove2me | Theorems.hex_56.hex_c7.Thm_GlobalTheory_SignedHC_strictInterlace_iff_descEnum
-- name    : GlobalTheory.SignedHC.strictInterlace_iff_descEnum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:37:26.047669+00:00
-- url     : https://prove2.me/theorems/56c752b5-0b3a-504b-9151-141c0f927185
-- title:
--   Signed HC: strict Interlace iff desc Enum
-- statement:
--   The Signed HC construction uses the strict Interlace iff desc Enum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L603-L614
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L603-L614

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

theorem GlobalTheory.SignedHC.strictInterlace_iff_descEnum {n : ℕ} {A B : Finset ℚ} (hA : A.card = n + 1) (hB : B.card = n) :
    StrictInterlace A B ↔ ∀ i : Fin n, descEnum B hB i < descEnum A hA i.castSucc ∧ descEnum A hA i.succ < descEnum B hB i := by sorry
