-- Prove2me | Theorems.hex_c4.hex_21.Thm_GlobalTheory_SignedHC_HePair_swap
-- name    : GlobalTheory.SignedHC.HePair.swap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T07:32:57.420632+00:00
-- url     : https://prove2.me/theorems/c4217613-524d-4d74-9a44-9ba73c78a9aa
-- title:
--   He Pair: swap
-- statement:
--   The He Pair construction uses the swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L534-L534
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L534-L534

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

theorem GlobalTheory.SignedHC.HePair.swap : ∀ {a b : Letter}, HePair a b → HePair a.swap b.swap := by sorry
