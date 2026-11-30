-- Prove2me | Theorems.hex_d2.hex_5e.Thm_GlobalTheory_SignedHC_IsRegular_eq_ofSign
-- name    : GlobalTheory.SignedHC.IsRegular.eq_ofSign
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:12:54.424091+00:00
-- url     : https://prove2.me/theorems/d25eaad3-82db-5c6c-aa3a-f3dfc061e7dc
-- title:
--   Is Regular: eq of Sign
-- statement:
--   The Is Regular construction uses the eq of Sign property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L97-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L97-L106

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

theorem GlobalTheory.SignedHC.IsRegular.eq_ofSign {S : SPar} (h : IsRegular S) : S = ofSign (entries S) (sign S) := by sorry
