-- Prove2me | Theorems.hex_71.hex_e1.Thm_GlobalTheory_GrowthShift_eventually_mul_inv_pow_le
-- name    : GlobalTheory.GrowthShift.eventually_mul_inv_pow_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T02:03:41.381316+00:00
-- url     : https://prove2.me/theorems/71e1b89f-fa1c-53d3-9b78-f90f6ff92763
-- title:
--   Growth Shift: eventually mul inv pow le
-- statement:
--   The Growth Shift construction uses the eventually mul inv pow le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankGrowthLimsupShiftLe.lean#L14-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankGrowthLimsupShiftLe.lean#L14-L33

import Mathlib
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Definitions.hex_a3.hex_30.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsAlgebraicIndependentGenericPoint
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProjPointIdealMemProjComponentsOfIsProjPureDim
import Definitions.hex_b8.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFormDegreeLeHilbertDegreeEvalNeZero
import Definitions.hex_d8.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankGrowthLimsupShiftLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MvPolynomial GlobalTheory.ChowHt GlobalTheory.CompHt Filter
open scoped ENNReal Topology
open GlobalTheory GlobalTheory.GrowthShift

theorem GlobalTheory.GrowthShift.eventually_mul_inv_pow_le (D e : ℕ) {a : ℝ≥0∞} (ha : a < 1) :
    ∀ᶠ k : ℕ in atTop, a * ((k : ℝ≥0∞) ^ D)⁻¹ ≤ (((k + e : ℕ) : ℝ≥0∞) ^ D)⁻¹ := by sorry
