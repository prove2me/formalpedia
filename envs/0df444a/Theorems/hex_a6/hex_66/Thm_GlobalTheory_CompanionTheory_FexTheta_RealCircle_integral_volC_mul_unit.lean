-- Prove2me | Theorems.hex_a6.hex_66.Thm_GlobalTheory_CompanionTheory_FexTheta_RealCircle_integral_volC_mul_unit
-- name    : GlobalTheory.CompanionTheory.FexTheta.RealCircle.integral_volC_mul_unit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:58:20.481653+00:00
-- url     : https://prove2.me/theorems/a66618d5-c823-5909-9678-3311461a03d1
-- title:
--   Real Circle: integral vol C mul unit
-- statement:
--   The Real Circle construction uses the integral vol C mul unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealWeilActionUnitRotation.lean#L22-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealWeilActionUnitRotation.lean#L22-L33

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_f7.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasTemperateGrowthConjPow
import Definitions.hex_67.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealWeilActionUnitRotation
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FexTheta GlobalTheory.CompanionTheory.FexTheta.RealCircle

theorem GlobalTheory.CompanionTheory.FexTheta.RealCircle.integral_volC_mul_unit {u : ℂ} (hu : ‖u‖ = 1) (F : ℂ → ℂ) :
    ∫ w, F (w * u) ∂volC = ∫ w, F w ∂volC := by sorry
