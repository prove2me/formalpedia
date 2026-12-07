-- Prove2me | Theorems.hex_92.hex_69.Thm_GlobalTheory_LTTilt_pow_sub_mem_of_hasSum
-- name    : GlobalTheory.LTTilt.pow_sub_mem_of_hasSum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:19:26.054634+00:00
-- url     : https://prove2.me/theorems/9269b683-51fe-54a9-aa03-916b0f013cbe
-- title:
--   LTTilt: pow sub mem of has Sum
-- statement:
--   The LTTilt construction uses the pow sub mem of has Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormLtOneOfNotIsUnit.lean#L241-L265
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormLtOneOfNotIsUnit.lean#L241-L265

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

theorem GlobalTheory.LTTilt.pow_sub_mem_of_hasSum (q : ℕ) (π : OC l) (F : PowerSeries (OC l))
    (hF : ∀ i, PowerSeries.coeff i (F - PowerSeries.X ^ q) ∈ span {π}) (x y : OC l)
    (hS : HasSum (fun i => ((PowerSeries.coeff i F * x ^ i : OC l) : ℂ_[l])) (y : ℂ_[l])) :
    x ^ q - y ∈ span {π} := by sorry
