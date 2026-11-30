-- Prove2me | Theorems.hex_90.hex_1a.Thm_GlobalTheory_SignedHC_exGrid_parD
-- name    : GlobalTheory.SignedHC.exGrid_parD
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:58:21.046135+00:00
-- url     : https://prove2.me/theorems/901a5120-3bc0-5b05-aa73-fd2846c7d45c
-- title:
--   Signed HC: ex Grid par D
-- statement:
--   The Signed HC construction uses the ex Grid par D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L1033-L1034
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L1033-L1034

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

theorem GlobalTheory.SignedHC.exGrid_parD : exGrid.parD 1 1 =
    plus {15, 14, 13, 2, 1, 0, -1, -3, -4, -5, -7} := by sorry
