-- Prove2me | Theorems.hex_73.hex_16.Thm_GlobalTheory_SignedHC_FarFrom_disjoint_block
-- name    : GlobalTheory.SignedHC.FarFrom.disjoint_block
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:58:12.766164+00:00
-- url     : https://prove2.me/theorems/7316a382-1234-5da7-a3d2-aa70eb8cf765
-- title:
--   Far From: disjoint block
-- statement:
--   The Far From construction uses the disjoint block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L364-L369
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L364-L369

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

theorem GlobalTheory.SignedHC.FarFrom.disjoint_block {c : ℚ} {t : ℕ} {S : SPar} (h : FarFrom c (((t : ℚ) + 1) / 2) S) :
    Disjoint (entries S) (TPar.block c t) := by sorry
