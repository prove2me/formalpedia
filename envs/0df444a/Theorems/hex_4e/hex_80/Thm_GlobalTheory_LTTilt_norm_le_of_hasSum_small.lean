-- Prove2me | Theorems.hex_4e.hex_80.Thm_GlobalTheory_LTTilt_norm_le_of_hasSum_small
-- name    : GlobalTheory.LTTilt.norm_le_of_hasSum_small
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T12:20:52.464868+00:00
-- url     : https://prove2.me/theorems/4e80caa3-ce13-5d89-9648-1602a391baa4
-- title:
--   LTTilt: norm le of has Sum small
-- statement:
--   The LTTilt construction uses the norm le of has Sum small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormLtOneOfNotIsUnit.lean#L267-L288
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormLtOneOfNotIsUnit.lean#L267-L288

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_76.hex_45.Def_GroundTheory_LocalFields_FormalGroups_LubinTateGroup
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ideal
open GlobalTheory GlobalTheory.LTTilt
open Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.LTTilt.norm_le_of_hasSum_small (π : OC l) (F : PowerSeries (OC l)) (h0 : PowerSeries.constantCoeff F = 0)
    (h1 : PowerSeries.coeff 1 F = π) (x y : OC l)
    (hS : HasSum (fun i => ((PowerSeries.coeff i F * x ^ i : OC l) : ℂ_[l])) (y : ℂ_[l]))
    (hx : ‖(x : ℂ_[l])‖ ≤ ‖(π : ℂ_[l])‖) : ‖(y : ℂ_[l])‖ ≤ ‖(π : ℂ_[l])‖ * ‖(x : ℂ_[l])‖ := by sorry
