-- Prove2me | Theorems.hex_c0.hex_70.Thm_GlobalTheory_LogCris_CupModel_isDPLog_mem
-- name    : GlobalTheory.LogCris.CupModel.isDPLog_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T17:06:59.761171+00:00
-- url     : https://prove2.me/theorems/c07031f3-abb2-53e2-b94e-5d23411b8334
-- title:
--   Cup Model: is DPLog mem
-- statement:
--   The Cup Model construction uses the is DPLog mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/FirstChernClassMemHodgeFiltration.lean#L25-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/FirstChernClassMemHodgeFiltration.lean#L25-L30

import Mathlib
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NegOnePowBoundaryTermsCancel
import Definitions.hex_08.hex_27.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_FirstChernClassMemHodgeFiltration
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
open CategoryTheory
open GlobalTheory GlobalTheory.LogCris GlobalTheory.LogCris.CupModel

theorem GlobalTheory.LogCris.CupModel.isDPLog_mem {B : Type} [CommRing B] {J : Ideal B} (δ : DividedPowers J) {v a : B}
    (h : IsDPLog δ v a) : a ∈ J := by sorry
