-- Prove2me | Theorems.hex_75.hex_84.Thm_GlobalTheory_LTTilt_eval_compat
-- name    : GlobalTheory.LTTilt.eval_compat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:19:34.875484+00:00
-- url     : https://prove2.me/theorems/7584ee42-6925-5917-a207-338f75df9ac0
-- title:
--   LTTilt: eval compat
-- statement:
--   The LTTilt construction uses the eval compat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormLtOneOfNotIsUnit.lean#L639-L679
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormLtOneOfNotIsUnit.lean#L639-L679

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
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.Prism GlobalTheory.AinfK Formalism.BasicNotions.Examples₂.LB IsLocalRing
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.LTTilt.eval_compat (K : FinExt l) {π : ↥(OL K)} (hπ : Irreducible π) {v : ℕ → OC l}
    (hv : ∀ n, v (n + 1) ^ (l ^ fK K) - v n ∈ span {intToOC K π}) (hv1 : ∀ n, ‖(v n : ℂ_[l])‖ < 1)
    (G : PowerSeries ↥(OL K)) {w : ℕ → OC l}
    (hw : ∀ n, HasSum (fun i => ((intToOC K (PowerSeries.coeff i G) * v n ^ i : OC l) : ℂ_[l])) (w n : ℂ_[l]))
    (n : ℕ) : w (n + 1) ^ (l ^ fK K) - w n ∈ span {intToOC K π} := by sorry
