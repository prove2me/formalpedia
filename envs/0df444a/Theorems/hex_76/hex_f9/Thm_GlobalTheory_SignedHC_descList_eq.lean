-- Prove2me | Theorems.hex_76.hex_f9.Thm_GlobalTheory_SignedHC_descList_eq
-- name    : GlobalTheory.SignedHC.descList_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:58:15.284555+00:00
-- url     : https://prove2.me/theorems/76f9aefb-734e-58be-85ea-78a43caf64c0
-- title:
--   Signed HC: desc List eq
-- statement:
--   The Signed HC construction uses the desc List eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L151-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L151-L153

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

theorem GlobalTheory.SignedHC.descList_eq {E : Finset ℚ} {L : List ℚ} (hL : L.Pairwise (· > ·)) (h : L.toFinset = E) : descList E = L := by sorry
