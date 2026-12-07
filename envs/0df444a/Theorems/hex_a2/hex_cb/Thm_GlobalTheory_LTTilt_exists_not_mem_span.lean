-- Prove2me | Theorems.hex_a2.hex_cb.Thm_GlobalTheory_LTTilt_exists_not_mem_span
-- name    : GlobalTheory.LTTilt.exists_not_mem_span
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:19:51.968379+00:00
-- url     : https://prove2.me/theorems/a2cbbba0-408e-5ab0-8701-1f78d55bf287
-- title:
--   LTTilt: exists not mem span
-- statement:
--   The LTTilt construction uses the exists not mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormLtOneOfNotIsUnit.lean#L290-L316
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormLtOneOfNotIsUnit.lean#L290-L316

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

theorem GlobalTheory.LTTilt.exists_not_mem_span (π : OC l) (hπ : ¬ IsUnit π) (F : PowerSeries (OC l))
    (h0 : PowerSeries.constantCoeff F = 0) (h1 : PowerSeries.coeff 1 F = π) (v : ℕ → OC l)
    (hS : ∀ n, HasSum (fun i => ((PowerSeries.coeff i F * v (n + 1) ^ i : OC l) : ℂ_[l])) (v n : ℂ_[l]))
    (hv1 : v 1 ≠ 0) : ∃ n, v n ∉ span {π} := by sorry
