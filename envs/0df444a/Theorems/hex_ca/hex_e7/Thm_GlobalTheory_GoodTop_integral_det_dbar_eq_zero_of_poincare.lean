-- Prove2me | Theorems.hex_ca.hex_e7.Thm_GlobalTheory_GoodTop_integral_det_dbar_eq_zero_of_poincare
-- name    : GlobalTheory.GoodTop.integral_det_dbar_eq_zero_of_poincare
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:47:35.833484+00:00
-- url     : https://prove2.me/theorems/cae78230-7628-5683-9506-497b86a354ad
-- title:
--   Good Top: integral det dbar eq zero of poincare
-- statement:
--   The Good Top construction uses the integral det dbar eq zero of poincare property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralAntiholomorphicJacobianEqZeroPoincareGro.lean#L41-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralAntiholomorphicJacobianEqZeroPoincareGro.lean#L41-L161

import Mathlib
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
import Definitions.hex_da.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLogCutoffCoordinateHyperplanesPoincareBounStatement
import Definitions.hex_ac.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormDetLeOfWeightedEntryBoundStatement
import Definitions.hex_74.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnOffCoordinateHyperplanesOfPoincareBoStatement
import Definitions.hex_70.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralDbarJacobianDetEqZeroOfCompactSupportStatement
import Definitions.hex_40.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenOffCoordinateHyperplanesStatement
import Definitions.hex_49.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareVolumeIntegrableOnCompactPuncturedPolydiStatement
import Definitions.hex_de.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareCoordinateLengthMemIccAndPosStatement
import Definitions.hex_1b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralAntiholomorphicJacobianEqZeroPoincareGro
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
open MeasureTheory Filter Topology GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.GoodTop
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff Matrix
open GlobalTheory GlobalTheory.GoodTop

theorem GlobalTheory.GoodTop.integral_det_dbar_eq_zero_of_poincare : ∀ {n : ℕ} (S : Finset (Fin n)) (U K : Set (V n)) (f : Fin n → V n → ℂ)
    (j : Fin n) (u : Equiv.Perm (Fin n)) (c : ℝ), IsOpen U → IsCompact K → K ⊆ U →
    (∀ v ∈ U, ∀ a ∈ S, ‖v a‖ ≤ 1 / 2) → (∀ i, ContDiffOn ℝ 2 (f i) (offHyp S U)) →
    (∀ v ∈ offHyp S U, v ∉ K → f j v = 0) → (∀ v ∈ offHyp S U, v ∈ K → ‖f j v‖ * poinWt S v (u j) ≤ c) →
    (∀ v ∈ offHyp S U, v ∈ K → ∀ i b, ‖dbar (f i) v (coordVec b)‖ * (poinWt S v (u i) * poinWt S v b) ≤ c) →
    IntegrableOn (fun v => (Matrix.of fun i b => dbar (f i) v (coordVec b)).det) (offHyp S U) ∧
      ∫ v in offHyp S U, (Matrix.of fun i b => dbar (f i) v (coordVec b)).det = 0 := by sorry
