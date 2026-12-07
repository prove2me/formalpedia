-- Prove2me | Theorems.hex_be.hex_13.Thm_GlobalTheory_LTTilt_isTiltOf_sum
-- name    : GlobalTheory.LTTilt.isTiltOf_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T12:19:39.842505+00:00
-- url     : https://prove2.me/theorems/be13a93c-b23d-5f70-9c0e-ad451fa6eff3
-- title:
--   LTTilt: is Tilt Of sum
-- statement:
--   The LTTilt construction uses the is Tilt Of sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormLtOneOfNotIsUnit.lean#L418-L425
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormLtOneOfNotIsUnit.lean#L418-L425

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
variable {O : Type} [CommRing O] {l : ℕ} [hl : Fact l.Prime] [Fact (¬ IsUnit (l : O))] {f : ℕ} {π : O}

theorem GlobalTheory.LTTilt.isTiltOf_sum {ι : Type} (s : Finset ι) {x : ι → PreTilt O l} {v : ι → ℕ → O}
    (h : ∀ i ∈ s, IsTiltOf f π (x i) (v i)) : IsTiltOf f π (∑ i ∈ s, x i) (fun n => ∑ i ∈ s, v i n) := by sorry
