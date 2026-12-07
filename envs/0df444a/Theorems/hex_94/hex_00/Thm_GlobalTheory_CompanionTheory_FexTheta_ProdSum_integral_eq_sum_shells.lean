-- Prove2me | Theorems.hex_94.hex_00.Thm_GlobalTheory_CompanionTheory_FexTheta_ProdSum_integral_eq_sum_shells
-- name    : GlobalTheory.CompanionTheory.FexTheta.ProdSum.integral_eq_sum_shells
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:56:18.321765+00:00
-- url     : https://prove2.me/theorems/9400b856-409f-5192-9862-83b0681d7722
-- title:
--   Prod Sum: integral eq sum shells
-- statement:
--   The Prod Sum construction uses the integral eq sum shells property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProductIntegralUnitShift.lean#L56-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProductIntegralUnitShift.lean#L56-L103

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_1b.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitMeasureFiniteCompactSupport
import Definitions.hex_2d.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductIntegralUnitShift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GroundTheory.Global.AdicLiesOver
open GlobalTheory.CompanionTheory.FexTheta
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FexTheta GlobalTheory.CompanionTheory.FexTheta.ProdSum
open GlobalTheory.CompanionTheory.ThetaUnits

theorem GlobalTheory.CompanionTheory.FexTheta.ProdSum.integral_eq_sum_shells {v : Pl} {F : (Qv v)ˣ → ℂ} (hm : Measurable F) {C : ℝ}
    (hC : ∀ x, ‖F x‖ ≤ C) (N : ℕ)
    (h0 : ∀ k : ℤ, (N : ℤ) < |k| → ∀ u ∈ unQ v, F (unifUnit (Qv v) ^ k * u) = 0) :
    ∫ x, F x ∂multHaar (Qv v) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N, ∫ u in unQ v, F (unifUnit (Qv v) ^ k * u) ∂multHaar (Qv v) := by sorry
