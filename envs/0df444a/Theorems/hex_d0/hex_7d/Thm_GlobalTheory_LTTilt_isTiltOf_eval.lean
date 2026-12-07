-- Prove2me | Theorems.hex_d0.hex_7d.Thm_GlobalTheory_LTTilt_isTiltOf_eval
-- name    : GlobalTheory.LTTilt.isTiltOf_eval
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T12:20:15.050901+00:00
-- url     : https://prove2.me/theorems/d07d3447-c468-540e-9f0f-cb88febeba4c
-- title:
--   LTTilt: is Tilt Of eval
-- statement:
--   The LTTilt construction uses the is Tilt Of eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormLtOneOfNotIsUnit.lean#L597-L616
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormLtOneOfNotIsUnit.lean#L597-L616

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
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.Prism GlobalTheory.AinfK Formalism.BasicNotions.Examples₂.LB
open GroundTheory.LocalField GroundTheory.LocalField.FormalGroup
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.LTTilt.isTiltOf_eval (K : FinExt l) {π : ↥(OL K)} (hπ : Irreducible π) {x : OCb l} {v : ℕ → OC l}
    (hx : IsTiltOf (fK K) (intToOC K π) x v) (hx0 : x ≠ 0) (G : PowerSeries ↥(OL K)) {w : ℕ → OC l} {z : OCb l}
    (hw : ∀ n, HasSum (fun i => ((intToOC K (PowerSeries.coeff i G) * v n ^ i : OC l) : ℂ_[l])) (w n : ℂ_[l]))
    (hz : IsTiltOf (fK K) (intToOC K π) z w) (M : ℕ) :
    z - ∑ i ∈ Finset.range M, red K (inO K (PowerSeries.coeff i G)) * x ^ i ∈ span {x ^ M} := by sorry
