-- Prove2me | Theorems.hex_d2.hex_d3.Thm_GlobalTheory_CompanLoc_hform_zero_left
-- name    : GlobalTheory.CompanLoc.hform_zero_left
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:35:12.198597+00:00
-- url     : https://prove2.me/theorems/d2d33d70-5d7e-527c-9954-d8211b1ad15d
-- title:
--   Compan Loc: hform zero left
-- statement:
--   The Compan Loc construction uses the hform zero left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LocalizationUnimodularCompanionEq.lean#L76-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LocalizationUnimodularCompanionEq.lean#L76-L79

import Mathlib
import Definitions.hex_64.hex_58.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_IsOrthCo
import Definitions.hex_d0.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalizationUnimodularCompanionEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.L2.PairingIndexBounds.F
noncomputable section
open GlobalTheory GlobalTheory.CompanLoc
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem GlobalTheory.CompanLoc.hform_zero_left {N : ℕ} (σ : E →+* E) (J : Matrix (Fin N) (Fin N) E) (y : Fin N → E) :
    Formalism.UG.hform σ J 0 y = 0 := by sorry
