-- Prove2me | Theorems.hex_6d.hex_43.Thm_P2M_FubiniStudyChowHeightFormula__Adr_Pre_cancel_c7242dcbe71b
-- name    : P2M_FubiniStudyChowHeightFormula__Adr_Pre_cancel_c7242dcbe71b
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:04:04.168301+00:00
-- url     : https://prove2.me/theorems/6d438fcb-060a-564d-b656-2b12e08aec01
-- title:
--   P2 M Fubini Study Chow Height Formula  Adr Pre cancel c7242dcbe71b: P2 M Fubini Study Chow Height Formula  Adr Pre cancel c7242dcbe71b
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Adr Pre cancel c7242dcbe71b construction uses the P2 M Fubini Study Chow Height Formula  Adr Pre cancel c7242dcbe71b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/CompAdd.lean#L33-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/CompAdd.lean#L33-L39

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_a8.hex_ac.Def_Development_WeilBound_LevelCriteria_IsLevOneIff
import Definitions.hex_19.hex_94.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_CompAdd
import Theorems.hex_da.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_cancel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DividedPowers GlobalTheory.Cris GlobalTheory.PDA
open FubiniStudyChowHeightFormula₂ FubiniStudyChowHeightFormula₂.Adr
open FubiniStudyChowHeightFormula₂.Adr.Pre
open GlobalTheory.PDA.Model TensorProduct
variable {B : Type} [CommRing B]

theorem P2M_FubiniStudyChowHeightFormula__Adr_Pre_cancel_c7242dcbe71b {n : ℕ} (hn : n ≠ 0) {x y : L ⊗[ℤ] L} (h : (n : L ⊗[ℤ] L) * x = n * y) : x = y := by sorry

alias «FubiniStudyChowHeightFormula₂».«Adr».«Pre».«cancel» := P2M_FubiniStudyChowHeightFormula__Adr_Pre_cancel_c7242dcbe71b
