-- Prove2me | Theorems.hex_b6.hex_3e.Thm_GlobalTheory_FactorDepth_depth_le_of_log_hom
-- name    : GlobalTheory.FactorDepth.depth_le_of_log_hom
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:51:11.22394+00:00
-- url     : https://prove2.me/theorems/b63ef0ac-7477-5429-b115-e907fe131caf
-- title:
--   Factor Depth: depth le of log hom
-- statement:
--   The Factor Depth construction uses the depth le of log hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetFactorDepthInChartChartIndependent.lean#L42-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetFactorDepthInChartChartIndependent.lean#L42-L72

import Mathlib
import Definitions.hex_90.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyValExtOfOverLa
import Definitions.hex_ab.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_NuAlgLeOfCharts
import Definitions.hex_ba.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsExpEqOfSubstLg
import Definitions.hex_42.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_GermLinearPartCoordinatePointZero
import Definitions.hex_51.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_TangentEqLcZero
import Definitions.hex_a1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetFactorDepthInChartChartIndependent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FactorDepth
open MvPowerSeries ReciprocityTheory.PGsh GlobalTheory.FGDepth
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)}

theorem GlobalTheory.FactorDepth.depth_le_of_log_hom {κ : Type} [Finite κ] {d : κ → ℕ} (G G' : ∀ b, LogFGL v (d b)) {ι : κ → Type}
    [∀ b, Fintype (ι b)] (u u' : ∀ b, ι b → Fin (d b) → C) (Φ : ∀ b, Fin (d b) → MvPowerSeries (Fin (d b)) C)
    (h0 : ∀ b e, constantCoeff (Φ b e) = 0) (hI : ∀ b e, MvIsInt v (Φ b e))
    (M : ∀ b, Matrix (Fin (d b)) (Fin (d b)) C)
    (hl : ∀ b e, subst (Φ b) ((G b).lg e) = ∑ f, M b e f • (G' b).lg f)
    (hu : ∀ b a, u b a = (M b).mulVec (u' b a)) (P : MvPolynomial (Σ b, ι b) C) :
    depth G' u' P ≤ depth G u P := by sorry
