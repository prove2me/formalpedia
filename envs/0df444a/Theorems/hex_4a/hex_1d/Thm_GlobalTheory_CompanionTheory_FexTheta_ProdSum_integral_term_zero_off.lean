-- Prove2me | Theorems.hex_4a.hex_1d.Thm_GlobalTheory_CompanionTheory_FexTheta_ProdSum_integral_term_zero_off
-- name    : GlobalTheory.CompanionTheory.FexTheta.ProdSum.integral_term_zero_off
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:56:57.40907+00:00
-- url     : https://prove2.me/theorems/4a1db7ba-d148-5f1f-94a7-7e7925d07eb6
-- title:
--   Prod Sum: integral term zero off
-- statement:
--   The Prod Sum construction uses the integral term zero off property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProductIntegralUnitShift.lean#L208-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProductIntegralUnitShift.lean#L208-L223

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

theorem GlobalTheory.CompanionTheory.FexTheta.ProdSum.integral_term_zero_off {Sp : Pl → Prop} {Sv B : Finset Pl} {f : ∀ v : Pl, (Qv v)ˣ → ℂ}
    (hB : ∀ v ∉ B, v ∉ Sv ∧ f v 1 = 1 ∧ (Sp v → ∀ k : ℤ, k ≠ 0 → f v (unifUnit (Qv v) ^ k) = 0))
    (m : Pl →₀ ℤ) (hSp : ∀ v, m v ≠ 0 → Sp v) {v : Pl} (hv : v ∉ B) (hmv : m v ≠ 0) :
    ∫ u, ∏ᶠ v, f v (tu Sv m u v) ∂muU Sv = 0 := by sorry
