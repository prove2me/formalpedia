-- Prove2me | Theorems.hex_c2.hex_7c.Thm_GlobalTheory_SignedHC_exGrid_lift
-- name    : GlobalTheory.SignedHC.exGrid_lift
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:58:21.916228+00:00
-- url     : https://prove2.me/theorems/c27c01db-2031-5695-b055-6109c64664fb
-- title:
--   Signed HC: ex Grid lift
-- statement:
--   The Signed HC construction uses the ex Grid lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L1053-L1056
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L1053-L1056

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

theorem GlobalTheory.SignedHC.exGrid_lift : exGrid.parD 1 0 = liftMinus 14 3 (exGrid.parD 0 0) ∧
    exGrid.parD 0 1 = liftPlus (-4) 3 (exGrid.parD 0 0) ∧ exGrid.parPi 1 = liftMinus 14 2 (exGrid.parPi 0) ∧
    exGrid.parD 1 0 ≠ liftPlus 14 3 (exGrid.parD 0 0) ∧ exGrid.parD 0 1 ≠ liftMinus (-4) 3 (exGrid.parD 0 0) := by sorry
