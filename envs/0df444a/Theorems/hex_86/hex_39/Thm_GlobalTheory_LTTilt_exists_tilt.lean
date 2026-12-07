-- Prove2me | Theorems.hex_86.hex_39.Thm_GlobalTheory_LTTilt_exists_tilt
-- name    : GlobalTheory.LTTilt.exists_tilt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:19:15.365745+00:00
-- url     : https://prove2.me/theorems/863944fc-0bff-5ea9-8a5d-f2d6b049bd8d
-- title:
--   LTTilt: exists tilt
-- statement:
--   The LTTilt construction uses the exists tilt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormLtOneOfNotIsUnit.lean#L345-L362
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormLtOneOfNotIsUnit.lean#L345-L362

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_76.hex_45.Def_GroundTheory_LocalFields_FormalGroups_LubinTateGroup
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Theorems.hex_43.hex_36.Thm_GlobalTheory_MemLoc_Model_exists_tilt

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

theorem GlobalTheory.LTTilt.exists_tilt : ∀ (l : ℕ) [Fact l.Prime] (f : ℕ), 0 < f → ∀ (π : OC l), ¬ IsUnit π → ((l : ℕ) : OC l) ∈ span {π} →
    ∀ (F : PowerSeries (OC l)), PowerSeries.constantCoeff F = 0 → PowerSeries.coeff 1 F = π →
      (∀ i, PowerSeries.coeff i (F - PowerSeries.X ^ (l ^ f)) ∈ span {π}) →
    ∀ v : ℕ → OC l,
      (∀ n, HasSum (fun i => ((PowerSeries.coeff i F * v (n + 1) ^ i : OC l) : ℂ_[l])) (v n : ℂ_[l])) →
      v 0 = 0 → v 1 ≠ 0 →
    ∃ x : OCb l, IsTiltOf f π x v ∧ x ≠ 0 ∧ ¬ IsUnit x ∧ (∀ x' : OCb l, IsTiltOf f π x' v → x' = x) ∧
      ∀ (P : LocPrime l) (AI : LocAinf l P) (g : GQ l) (w : ℕ → OC l),
        (∀ n, (w n : ℂ_[l]) = AI.actC g (v n)) → IsTiltOf f π (AI.actT g x) w := by sorry
