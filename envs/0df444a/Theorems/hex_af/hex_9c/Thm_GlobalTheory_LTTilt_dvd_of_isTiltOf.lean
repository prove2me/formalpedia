-- Prove2me | Theorems.hex_af.hex_9c.Thm_GlobalTheory_LTTilt_dvd_of_isTiltOf
-- name    : GlobalTheory.LTTilt.dvd_of_isTiltOf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T12:19:49.16649+00:00
-- url     : https://prove2.me/theorems/af9cd882-394a-5527-986c-28f8d4e8114a
-- title:
--   LTTilt: dvd of is Tilt Of
-- statement:
--   The LTTilt construction uses the dvd of is Tilt Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormLtOneOfNotIsUnit.lean#L485-L499
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormLtOneOfNotIsUnit.lean#L485-L499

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
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.LTTilt.dvd_of_isTiltOf {f : ℕ} (hf : 0 < f) {π : OC l} (hπ : ¬ IsUnit π) (hπl : ((l : ℕ) : OC l) ∈ span {π})
    {y X : OCb l} {d e : ℕ → OC l} (hy : IsTiltOf f π y d) (hX : IsTiltOf f π X e) (hX0 : X.untilt ≠ 0)
    (hde : ∀ n, ‖(d n : ℂ_[l])‖ ≤ ‖(e n : ℂ_[l])‖) : X ∣ y := by sorry
